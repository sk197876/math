(** Kolasiński, Lemma 9.18. Choose the smooth normal cutoff with
    plateau at radius 128s and support inside radius 256s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP NormDifferentialLinear NormDifferentialDirectional
  NormDifferentialLocalAgreement NormOpenDomainLaws CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From Allard Require Import AllardRadialSmoothLocalisation AllardZeroSetTangencyOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetNormalCutoff.
Variables (R : realType) (l : nat).
Local Notation E := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R l).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Variable s : R.

Theorem mk2_9_18_normal_cutoff_exists : 0 < s ->
  exists (omega : E -> R^o) (Domega : E -> Hom E R^o),
    [ /\ norm_class_all_orders hN hAbs setT omega,
      (forall y, has_norm_differential N abs setT omega y (Domega y)),
      (forall y, 256*s <= N y -> omega y = 0 /\ Domega y = 0) &
      forall y, N y < 128*s -> omega y = 1 /\ Domega y = 0 ].
Proof.
move=> s0.
pose C := metric_closed_ball (0:X) (128*s).
pose O := metric_open_ball (0:X) (256*s).
have inside : C `<=` O.
  move=> y Cy.
  apply: le_lt_trans Cy _.
  by rewrite ltr_pM2r ?ltr_nat.
have [omega [Domega [P [K [M [[open_P [C_P one]] [compact_K [K_O outside]] _
  [smooth diff] _]]]]]] := @allard_radial_smooth_localisation R l O C
    (metric_open_ball_open (0:X) (256*s)) (@euclidean_closed_metric_ball_compact R l (0:X) (128*s)) inside.
exists omega, Domega; split=> //.
- move=> y large; apply: outside=> Ky.
  have Oy := K_O y Ky.
  move: Oy; rewrite /O /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  by rewrite ltNge large.
move=> y small.
have Cy : C y by rewrite /C /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN; exact: ltW.
have Py := C_P y Cy.
split; first exact: one y Py.
have [r [r0 all_P]] := @open_norm_domain_interior R l P y open_P Py.
have constant := @norm_differential_constant R E R^o N abs hN hAbs setT y 1 (norm_full_domain_interior N y).
have same := @norm_differential_local_agreement R E R^o N abs hN setT setT
  (fun _ => 1) omega y 0 r r0 (fun _ _ => iff_refl True)
  (fun v vr _ => esym (one _ (all_P v vr))) constant.
exact: (@norm_differential_unique R E R^o N abs hN hAbs setT omega y (Domega y) 0 (diff y) same).
Qed.

End DecaySheetNormalCutoff.
