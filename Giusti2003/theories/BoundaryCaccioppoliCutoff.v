(** Giusti (2003), section 10.2, equation (10.20), using (6.68).
    The homogeneous test with the squared cutoff leaves precisely
    the energy of the factor differentiated on the cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP Hom NormHigherCurveDerivativeUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticCutoffIdentity
  EllipticCutoffDifferential EllipticGradientTestBound MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic SummableIncreasingLimits SummableRealFunctionUP SummableRealArithmetic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCaccioppoliCutoff.
Variables (R : realType) (S : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Variable A : S_m H R^o 2.
Local Notation energy := (elliptic_form_value A).
Variable v : S -> Y.
Variable Dv : S -> H.
Variable eta : S -> R.
Variable J : S -> Hom X R^o.
Local Notation P x := (hom_comp (scalar_coefficient_linear_map (v x)) (J x)).
Local Notation Dcut x := (P x+eta x*:Dv x).
Local Notation Dtest x := ((2*eta x)*:P x+(eta x)^+2*:Dv x).

Lemma giusti_10_20_cutoff_energy_pointwise (M L : R) x :
  0 <= M -> 0 <= L ->
  (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E ->
  (forall u, `|J x u| <= L*NX u) ->
  energy (P x) (P x) <= M*L^+2*(NY (v x))^+2.
Proof.
move=> hM hL hA hJ.
have hBound := @elliptic_form_value_bound R H NH GH A M hA (P x) (P x).
have hRank := @elliptic_cutoff_rank_one_bound R m k (J x) (v x) L hL hJ.
have hN : 0 <= NH (P x) := inner_norm_nonnegative hH _.
have hR : 0 <= L*NY (v x) := mulr_ge0 hL (inner_norm_nonnegative _ _).
have hSq : (NH (P x))^+2 <= (L*NY (v x))^+2 by rewrite (ler_sqr hN hR).
apply: le_trans (ler_norm _) (le_trans hBound _).
have eLeft : M*NH (P x)*NH (P x) = M*(NH (P x))^+2 by ring.
have eRight : M*L^+2*(NY (v x))^+2 = M*(L*NY (v x))^+2.
  rewrite (exprMn 2); ring.
rewrite eLeft eRight.
exact: (@ler_wpM2l R M hM _ _ hSq).
Qed.

Theorem giusti_10_20_homogeneous_cutoff_energy_majorized (w : S -> R) (c a b d : R) :
  I w d ->
  I (fun x => energy (Dcut x) (Dcut x)) b ->
  I (fun x => energy (Dv x) (Dtest x)) 0 ->
  measure_almost_everywhere mu [set x | energy (P x) (P x) <= w x] ->
  c*a <= b -> c*a <= d.
Proof.
move=> hW hF hTest hMajor hCoercive.
have hP := @real_total_integral_subtract R S mu hm _ _ b 0 hF hTest.
have eP : (fun x => energy (Dcut x) (Dcut x)-energy (Dv x) (Dtest x)) =
    fun x => energy (P x) (P x).
  by apply: funext=> x; rewrite elliptic_cutoff_energy_identity addrK.
rewrite eP subr0 in hP.
apply: le_trans hCoercive _.
by move: (@summable_total_integral_le_almost R S mu hm _ _ _ _ hP hW hMajor); rewrite lee_fin.
Qed.

Theorem giusti_10_20_homogeneous_cutoff_energy (M L c a b d : R) :
  0 <= M -> 0 <= L ->
  (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E ->
  (forall x u, `|J x u| <= L*NX u) ->
  I (fun x => (NY (v x))^+2) d ->
  I (fun x => energy (Dcut x) (Dcut x)) b ->
  I (fun x => energy (Dv x) (Dtest x)) 0 ->
  c*a <= b -> c*a <= M*L^+2*d.
Proof.
move=> hM hL hA hJ hV hF hTest hCoercive.
pose w x := M*L^+2*(NY (v x))^+2.
have hW : I w (M*L^+2*d) := @real_total_integral_scale R S mu hm _ d (M*L^+2) hV.
apply: (@giusti_10_20_homogeneous_cutoff_energy_majorized w c a b _ hW hF hTest _ hCoercive).
apply: (@measure_almost_everywhere_mono R S mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
exact: (@giusti_10_20_cutoff_energy_pointwise M L x hM hL hA (hJ x)).
Qed.
End BoundaryCaccioppoliCutoff.
