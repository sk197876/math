(** Giusti (2003), section 10.3, equation (10.41) and the proof
    of Lemma 10.2. Move the coefficient error to the volume load,
    then write the at-centre coefficients in the signed weak form
    used in Theorem 10.9. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerMetric FiniteCoordinates Hom SymmetricForms EllipticSystemForms EllipticSymbolOperator
  EllipticEnergyComparison EllipticTestExtension CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic TotalScalarCutoff SummableRealFunctionUP Bilinear.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryHessianCoefficientContraction DirichletConstantStrongToWeak
  BoundaryDirichletZeroExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFreezeHessianEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Form := (S_m H R^o 2).
Local Notation e := (@coordinate_basis R m).
Local Notation a := (@elliptic_form_value R H).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi r := (@giusti_10_7_half_cube_interior R n r).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W g v := (is_measure_integral (mu W) (real_total_integrand g) v%:E).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation entry F l j := (fun x => F x (e l) j).
Local Notation P r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).

Local Lemma giusti_10_44_hessian_contraction_difference (A B : Form) (W : 'I_m -> H) :
  contract (A-B) W = contract A W-contract B W.
Proof.
apply/ffunP=> j.
have e0 (x y : Y) : (x-y) j = x j-y j by rewrite !ffunE.
rewrite e0.
rewrite !giusti_10_44_hessian_contraction_coordinates -sumrB.
apply: eq_bigr=> i _; rewrite -sumrB.
apply: eq_bigr=> l _; rewrite -sumrB.
apply: eq_bigr=> z _.
rewrite /elliptic_coefficient elliptic_form_value_sub mulrBl.
by [].
Qed.

Variables (A : X -> Form) (A0 : Form).
Local Notation delta := (fun x => A0-A x).
Local Notation load A W := (fun x => contract (A x) (fun i => W i x)).
Local Notation g1 g W := (fun x => g x-load delta W x).

Theorem giusti_10_44_frozen_hessian_weak_equation r (F : X -> H) (W : 'I_m -> X -> H) (g : X -> Y) :
  0 < r ->
  (forall i l j, P r i (entry F l j) (entry (W i) l j)) ->
  measure_almost_everywhere (mu (Q r)) [set x : E | g x = -load A W x] ->
  forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
    I half (fun x => a A0 (F x) (D phi x)) s /\ I half (fun x => dotY (g1 g W x) (phi x)) s.
Proof.
move=> hr hW hG phi hPhi.
have [hUM _] := @giusti_10_7_half_cube_volume R n r hr.
have hSub : Q r `<=` half.
  rewrite -(@giusti_10_20_full_cube_half R n r hr).
  by move=> x [hx _].
have hG0 : measure_almost_everywhere (mu (Q r))
    [set x : E | forall j, g1 g W x j =
      -(\sum_(i < m) \sum_(l < m) \sum_(z < k) elliptic_coefficient A0 i j l z * W i x (e l) z)].
  apply: (@measure_almost_everywhere_mono R E (mu (Q r)) (hm (Q r)) _ _ _ hG)=> x hx j.
  change (g x = -load A W x) in hx.
  have e0 : g1 g W x = -contract A0 (fun i => W i x).
    rewrite hx giusti_10_44_hessian_contraction_difference.
    by rewrite opprB addrA addNr add0r.
  by rewrite e0 ffunE [in LHS]giusti_10_44_hessian_contraction_coordinates.
have [s [hs hData]] := @giusti_10_41_constant_strong_to_weak R m k (Q r) (Qi r) A0
  F W (g1 g W) hUM hW hG0 phi hPhi.
have hS := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hSub hUM _ _ hs.
have hSD := @giusti_10_32_zero_extension_signed_integral R m (Q r) half hSub hUM _ _ hData.
exists s; split.
- apply: (measure_integral_graph_equivalent _ hS)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on.
  have hD0 := (@elliptic_test_restricted_gradient R m k (Q r) phi hPhi).2 x hx.
  by rewrite total_scalar_cutoff_off // hD0 (bil0r (elliptic_form_symmetric_bilinear A0).1).
apply: (measure_integral_graph_equivalent _ hSD)=> x z.
rewrite !real_total_integrand_graph.
case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on.
have [K [_ [hK hOff]]] := hPhi.2.
by rewrite total_scalar_cutoff_off // (hOff x (fun h => hx (@hK x h))) (bil0r (@euclidean_inner_bilinear R k)).
Qed.
End BoundaryFreezeHessianEquation.
