(** Giusti (2003), Theorem 10.5, p. 354 and equation (10.19).
    The integral against a compact test on a smaller patch is
    the same on that patch and on the upper half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  FiniteCoordinates EllipticSystemForms EllipticTestExtension CurrentMapDifferential Hom Bilinear SymmetricForms
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP TotalScalarCutoff RestrictedTotalLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousTestRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (P U : set E).
Hypotheses (hUP : U `<=` P) (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb P).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation nu := (measure_restrict Leb U).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).

Lemma giusti_10_5_supported_integral_restriction (f : E -> R) b :
  (forall x, ~ U x -> f x=0) -> (I mu f b <-> I nu f b).
Proof.
move=> hOff.
have hUM0 := @measure_restrict_measurable R E Leb P U hUM.
have eNu : measure_restrict mu U=nu.
  apply: funext=> S; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x.
  - by move=> [_ h].
  by move=> h; split=> //; exact: (@hUP x h.1).
have eF : total_scalar_cutoff U f=f.
  apply: funext=> x; case: (pselect (U x))=> hx; first by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff.
have h := @restricted_real_integral_cutoff_iff R E mu hm U f b%:E hUM0.
rewrite eNu eF in h.
exact (iff_sym h).
Qed.

Theorem giusti_10_5_homogeneous_test_restriction (A : S_m H R^o 2) (F : X -> H) (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  let form x := elliptic_form_value A (F x) (@current_map_differential R m k setT theta x) in
  I mu form 0 <-> I nu form 0.
Proof.
move=> hf form.
apply: (@giusti_10_5_supported_integral_restriction form 0)=> x hx.
have hOff := (@elliptic_test_restricted_gradient R m k U theta hf).2.
by rewrite /form hOff // (bil0r (elliptic_form_symmetric_bilinear A).1).
Qed.
End BoundaryHomogeneousTestRestriction.
