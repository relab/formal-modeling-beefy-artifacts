package main

import "testing"

// The simulator agrees with TLC on the traces of the replay harnesses: every
// step is enabled, and the final states are those the harnesses assert.
func TestReplayHarnesses(t *testing.T) {
	want := map[string]struct{ now, lag int }{
		"MC_AlphaStarWitness":  {7, 6},
		"MC_AlphaStarWitness2": {17, 4},
		"MC_FaultyVoteLag":     {63, 29},
	}
	for _, h := range harnesses {
		w := want[h.name]
		m, err := replayHarness("..", h)
		if err != nil {
			t.Fatal(err)
		}
		if m.Now != w.now || m.Lag() != w.lag {
			t.Errorf("%s: now = %d, lag = %d; want %d, %d", h.name, m.Now, m.Lag(), w.now, w.lag)
		}
	}
}

// The strategy is never stuck, its invariant holds in every state, and the
// lag exceeds half the number of iterations.
func TestLadder(t *testing.T) {
	l := NewLadder()
	for l.Iter < 2000 {
		if failed := l.Invariant(); len(failed) > 0 {
			t.Fatalf("iteration %d, pc = %q: the invariant fails: %v", l.Iter, l.PC, failed)
		}
		if err := l.Step(); err != nil {
			t.Fatal(err)
		}
	}
	if lag := l.M.Lag(); 2*lag <= l.Iter {
		t.Errorf("lag %d after %d iterations", lag, l.Iter)
	}
}
