--------------------------- MODULE BeefyRTSilent ----------------------------
(**************************************************************************)
(* The real-time model of BeefyRT.tla with silent faulty validators: they *)
(* vote for no height except genesis, for which every validator has voted *)
(* in Init. The next-state relation is that of BeefyRT.tla without the    *)
(* steps of the faulty validators (FaultyNext). BeefyRTSilent_proofs.tla  *)
(* proves the lag bound Alpha for this model; with faulty votes, Alpha is *)
(* not a bound (MC_FaultyVoteLag.tla).                                    *)
(**************************************************************************)
EXTENDS BeefyRT

SilentNext == EnvNext \/ HonestNext

SilentSpec == Init /\ [][SilentNext]_vars

FairSilentSpec == SilentSpec /\ Fairness

=============================================================================
