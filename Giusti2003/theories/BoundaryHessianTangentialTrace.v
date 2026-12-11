(** Giusti (2003), section 10.2, equations (10.26)–(10.27).
    Tangential differentiation preserves the homogeneous
    equation and the zero trace on the flat face.  Identify
    the weak gradient of the differentiated solution with
    the corresponding column of the actual weak Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundarySquareRestriction.
From Giusti2003 Require Import BoundarySummedDerivativeLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianTangentialTrace.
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
Local Notation t := (a*r).
Local Notation mass s := (s*(2*s)^+n).

Theorem giusti_10_26_tangential_hessian_trace (u : X -> Y) (F : X -> H)
    (G : 'I_m -> X -> H) (b : 'I_m -> R) :
  TD r u F ->
  (forall j i l, Weak r j (coord F i l) (coord (G j) i l)) ->
  (forall j, sqM (Q r) (G j) (b j)) ->
  forall s : 'I_n, exists (v : X -> Y) (K : X -> H) d,
    TD t v K /\ AE (Q t) [set x : E | K x=G (lift ord0 s) x] /\
    I (Q t) (sq K) d /\ d <= b (lift ord0 s).
Proof.
move=> hTrace hG hGB s.
have ht : 0 < t := mulr_gt0 ha hr.
have htr : t <= r.
  have h := @ler_wpM2r R r (ltW hr) a 1 (ltW ha1).
  by rewrite mul1r in h.
have hSub := @giusti_10_7_half_cube_nested R n t r htr.
have [hQt eVol] := @giusti_10_7_half_cube_volume R n t ht.
have hmT : mu (Q t) setT = (mass t)%:E by rewrite /measure_restrict setIT eVol.
have hm0 : 0 <= mass t :=
  mulr_ge0 (ltW ht) (exprn_ge0 n (mulr_ge0 (ler0n R 2) (ltW ht))).
have [hMeas [d [hd hB]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hm
  (Q r) (Q t) hSub hQt (G (lift ord0 s)) (b (lift ord0 s)) (hGB (lift ord0 s)).1 (hGB (lift ord0 s)).2.
have hTmp := @giusti_10_19_concentric_half_cube_regularity R n k A M0 c r a hMC hc hr ha ha1 hA hRank
  1%N 0%N u F hTrace.
destruct hTmp as (v & z & K & Z & ev & eK & hTD & hV & hK & [ez eZ] & hLayer).
rewrite ez eZ in hLayer.
have eP : half `&` @giusti_10_20_full_cube R n (a^+1*r)=Q t.
  by rewrite expr1; exact: giusti_10_20_full_cube_half ht.
have hIncl : Q t `<=` half `&` @giusti_10_20_full_cube R n (a^+1*r).
  by rewrite eP; exact: subset_refl.
have hG0 i z0 : L (Q t) (coord (G (lift ord0 s)) i z0).
  pose S := G (lift ord0 s).
  have hM0 : @is_measure_measurable_function R E ST (mu (Q t)) (total_scalar_function (coord S i z0)).
    apply: (@real_total_scalar_measurable R E (mu (Q t)) (hM (Q t))).
    exact: (@measurable_total_borel_postcomposition R E HT RT (mu (Q t)) (hM (Q t)) S _ hMeas
      (continuous_borel_function (@elliptic_hom_entry_continuous R m k i z0))).
  have hDom x : (coord S i z0 x)^+2 <= sq S x.
    have h : `|coord S i z0 x|^+2 <= sq S x.
      rewrite (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH (S x))).
      exact: (@hom_entry_le_norm R m k (S x) i z0).
    by rewrite -normrX (ger0_norm (sqr_ge0 _)) in h.
  exact: (@giusti_10_22_ltwo_of_dominating_moment R E (mu (Q t)) (hM (Q t))
    (coord S i z0) (sq S) d hM0 hd hDom).1.
have hEqual i z0 : AE (Q t) [set x : E | coord (K [:: s]) i z0 x=coord (G (lift ord0 s)) i z0 x].
  have hGK := @giusti_10_3_weak_derivative_restrict R m (Q t) (Q r) (QI t) (QI r) hSub
    1%N (gt_one_coordinate_multiindex (lift ord0 s)) _ _ (hG (lift ord0 s) i z0).
  have hK0 := (hLayer.1 [::s] (leqnn 1)).2 i z0.
  have hL : L (Q t) (coord (K [:: s]) i z0).
    by move: hK0.1; rewrite eP.
  have hW := hLayer.2 [::] s (ltn0Sn 0) i z0.
  rewrite eK in hW.
  have hK1 := @giusti_10_3_weak_derivative_restrict R m (Q t) _ (QI t) _ hIncl
    1%N (gt_one_coordinate_multiindex (lift ord0 s)) _ _ hW.
  exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N (Q t) (QI t) hQt 2 (mass t)
    (gt_one_coordinate_multiindex (lift ord0 s)) _ _ _ (ltr1n R 2) hm0 hmT hK1 hGK hL (hG0 i z0)).
have hAE : AE (Q t) [set x : E | K [::s] x=G (lift ord0 s) x].
  pose J := [the choiceType of ('I_m * 'I_k)%type].
  pose P (ij : J) := [set x : E | coord (K [::s]) ij.1 ij.2 x = coord (G (lift ord0 s)) ij.1 ij.2 x].
  have hAll := @measure_almost_everywhere_countable R E J (mu (Q t)) (hM (Q t)) setT P
    (countableP _) (fun ij _ => hEqual ij.1 ij.2).
  apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _ hAll)=> x hx.
  change (K [::s] x=G (lift ord0 s) x).
  rewrite {1}(@hom_rank_one_sum R m k (K [::s] x)) {1}(@hom_rank_one_sum R m k (G (lift ord0 s) x)).
  apply: eq_bigr=> i _; congr (euclidean_rank_one_hom _ _).
  by apply/ffunP=> j; exact: (hx (i,j) Logic.I).
exists (v [::s]),(K [::s]),d; split.
- have h := hTD [::s].
  have hEq : half `&` @giusti_10_20_full_cube R n (a^+0*t) =
      half `&` @giusti_10_20_full_cube R n (a^+1*r) by rewrite expr0 expr1 mul1r.
  by split; [rewrite hEq; exact: h.1|exact: h.2].
split=> //; split=> //.
apply: (@measure_integral_almost_equal R E (mu (Q t)) (hM (Q t)) _ _ _ hd).
apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _ hAE)=> x hx.
by exists ((NH (K [::s] x))^+2)%:E; rewrite !real_total_integrand_graph hx.
Qed.
End BoundaryHessianTangentialTrace.
