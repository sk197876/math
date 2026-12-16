(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    A missing set smaller than the volume of each sampling
    ball cannot contain any one of those balls. Select the
    evaluation points from the remaining set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology CoveringFamilyUP EuclideanBallVolume EuclideanLebesgueDimensions MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SamplingOutsideExceptionalSet.
Variables (R : realType) (n d : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation ball := (@metric_open_ball R X).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).

Theorem isakov_lemma_1_sample_outside_exceptional_set (e : X) (p : 'I_d -> X)
    (S : set X) (rho gamma : R) :
  0 < rho -> 0 <= gamma -> gamma < rho^+n ->
  (forall j, ball (p j) rho `<=` ball (0:X) 1 `&` ball e 1) ->
  (L ((ball (0%R:X) 1%R `&` ball e 1%R) `\` S) <= gamma%:E * L (ball (0%R:X) 1%R `&` ball e 1%R))%E ->
  exists samples : 'I_d -> X, forall j, (ball (p j) rho `&` S) (samples j).
Proof.
move=> rho0 gamma0 gamma_lt inside small.
have omega0 := (euclidean_unit_ball_volumeE R n).2.
have measure_L := @euclidean_lebesgue_is_measure R n.
have volume a t : 0 < t -> L (ball a t) = (omega*t^+n)%:E.
  move=> t0.
  have ballE : ball a t = [set z : X | `|z-a| < t].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite ballE euclidean_ball_measure.
have lens_mass : (L (ball (0%R:X) 1%R `&` ball e 1%R) <= omega%:E)%E.
  have bound := @measure_mono R X L measure_L (ball (0:X) 1 `&` ball e 1) (ball (0:X) 1)
    (fun x hx => hx.1).
  by rewrite (volume _ _ ltr01) expr1n mulr1 in bound.
have choices j : exists y, (ball (p j) rho `&` S) y.
  case: (pselect (exists y, (ball (p j) rho `&` S) y))=> // missing.
  have contains : ball (p j) rho `<=` (ball (0:X) 1 `&` ball e 1) `\` S.
    move=> x close; split; first exact: inside j x close.
    by move=> Sx; apply: missing; exists x.
  have all := le_trans (measure_mono measure_L contains) small.
  have gammaE0 : (0 <= gamma%:E)%E by rewrite lee_fin.
  have scaled := lee_wpmul2l gammaE0 lens_mass.
  have strict : (gamma%:E*omega%:E < L (ball (p j) rho))%E.
    by rewrite volume // -EFinM lte_fin mulrC (ltr_pM2l omega0).
  by move: (lt_le_trans strict (le_trans all scaled)); rewrite ltxx.
have [samples at_samples] := choice choices.
by exists samples.
Qed.

End SamplingOutsideExceptionalSet.
