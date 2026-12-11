(** Giusti (2003), section 10.2, equations (10.18) and
    (10.26).  The actual weak Hessian on the comparison
    cube is symmetric and satisfies the constant-coefficient
    equation almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence RestrictedTotalLone MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  TotalScalarCutoff CurrentMapDifferential EllipticTestExtension SymmetricForms Bilinear
  FiniteBorelProductRestriction RestrictedFunctionMeasurability TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness SobolevMixedWeakDerivative.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundaryWeakGradientOnPatch BoundaryHomogeneousStrongEquation.
From Giusti2003 Require Import BoundaryGradientCoordinateLtwo.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeHessianEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation QI s := (@giusti_10_7_half_cube_interior R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation AE W P := (measure_almost_everywhere (mu W) P).
Local Notation M W F := (@is_measure_measurable_function R E HT (mu W) (partial_function_total (F : E -> HT))).
Local Notation L W f := (total_scalar_lp (mu W) (2:R)%:E f).
Variables (A : S_m H R^o 2) (M0 c a r : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*s)) 0%N u F).
Local Notation sqM W F b := (M W F /\ I W (sq F) b).
Local Notation Weak s i := (has_weak_derivative (QI s) (gt_one_coordinate_multiindex i)).
Local Notation mass s := (s*(2*s)^+n).

Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coeff := (elliptic_coefficient A).

Theorem giusti_10_26_half_cube_hessian_equation (u : X -> Y) (F : X -> H)
    (G : 'I_m -> X -> H) bF (b : 'I_m -> R) :
  TD r u F ->
  I (Q r) (sq F) bF ->
  (forall j i l, Weak r j (coord F i l) (coord (G j) i l)) ->
  (forall j, sqM (Q r) (G j) (b j)) ->
  AE (Q r) [set x : E |
    (forall j, \sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(G i x (e l) z)=0) /\
    (forall i j, G i x (e j)=G j x (e i))].
Proof.
move=> [hEq [psi [a0 [b0 [a_j [b_j [hU [hF [hPsi [hUA [hFA [hLa hLb]]]]]]]]]]]] hbF hG hGB.
have [hQr eVol] := @giusti_10_7_half_cube_volume R n r hr.
have hmT : mu (Q r) setT = (mass r)%:E by rewrite /measure_restrict setIT eVol.
have hm0 : 0 <= mass r :=
  mulr_ge0 (ltW hr) (exprn_ge0 n (mulr_ge0 (ler0n R 2) (ltW hr))).
have eP : half `&` @giusti_10_20_full_cube R n (a^+0*r)=Q r.
  by rewrite expr0 mul1r; exact: giusti_10_20_full_cube_half hr.
have hQH : Q r `<=` half by rewrite -eP; move=> x hx; exact: hx.1.
have eR := @measure_restrict_nested_subset R E Leb half (Q r) hQH.
have hF0 := @measurable_function_for_restricted_measure R E HT (mu half) (hM half) (Q r) _ hF.1.
rewrite eR in hF0.
have hFL := @giusti_10_26_gradient_coordinate_ltwo R m k E (mu (Q r)) (hM (Q r)) F bF hF0 hbF.
have hGL s := @giusti_10_26_gradient_coordinate_ltwo R m k E (mu (Q r)) (hM (Q r))
  (G s) (b s) (hGB s).1 (hGB s).2.
have hEq0 theta : is_elliptic_system_test (Q r) theta ->
    I (Q r) (fun x => elliptic_form_value A (F x) (D theta x)) 0.
  move=> hTheta.
  have h := hEq theta ltac:(by rewrite eP).
  rewrite -eR.
  apply: (@restricted_real_integral_cutoff_iff R E (mu half) (hM half) (Q r) _ _
    (@measure_restrict_measurable R E Leb half (Q r) hQr)).2.
  have hOff := (@elliptic_test_restricted_gradient R m k (Q r) theta hTheta).2.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph.
  case: (pselect (Q r x))=> hx; first by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff // (bil0r (elliptic_form_symmetric_bilinear A).1).
have hp : (1:R) < 2 by rewrite ltr1n.
have hStrong := @giusti_10_18_homogeneous_strong_equation R n k (Q r) (QI r) hQr A
  2 (mass r) M0 hp hm0 hmT (ltW hMC) hA F (fun i j l => coord (G i) j l) hFL
  (fun i j l => conj (hGL i j l) (hG i j l)) hEq0.
have hFirst := @giusti_10_3_weak_gradient_on_patch R n k (Q r) (QI r) hQr hQH
  u F psi (mass r) a0 b0 a_j b_j hm0 hmT
  hU.1 hU.2 hF.1 hF.2 hPsi hUA hFA hLa hLb.
have hMixed i j l : AE (Q r) [set x : E | G i x (e j) l=G j x (e i) l].
  have h := @gt_7_3_mixed_coordinate_weak_derivative R m (Q r) (QI r) j i
    (fun x => u x l) (coord F j l) (coord F i l) (coord (G i) j l)
    (hFirst j l) (hFirst i l) (hG i j l).
  exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N (Q r) (QI r) hQr 2 (mass r)
    (gt_one_coordinate_multiindex j) _ _ _ hp hm0 hmT h (hG j i l) (hGL i j l) (hGL j i l)).
pose J := [the choiceType of ('I_m * 'I_m * 'I_k)%type].
pose P (ij : J) := [set x : E | G ij.1.1 x (e ij.1.2) ij.2=G ij.1.2 x (e ij.1.1) ij.2].
have hAll := @measure_almost_everywhere_countable R E J (mu (Q r)) (hM (Q r)) setT P
  (countableP _) (fun ij _ => hMixed ij.1.1 ij.1.2 ij.2).
have hBoth := @measure_almost_everywhere_and R E (mu (Q r)) (hM (Q r)) _ _ hStrong hAll.
apply: (@measure_almost_everywhere_mono R E (mu (Q r)) (hM (Q r)) _ _ _ hBoth)=> x [hA0 hM0].
split; first exact: hA0.
by move=> i j; apply/ffunP=> l; exact: (hM0 (i,j,l) Logic.I).
Qed.
End BoundaryHalfCubeHessianEquation.
