(** Giusti (2003), section 10.2, proof of (10.39). Compare
    the oscillation of a Hessian column with the oscillation
    of its homogeneous part, using the minimum at the mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric InnerNormInequalities Hom MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  EllipticFiniteTestIntegrals EllipticL2SquaredIntegral PartialFunctionBasic MeasurableFunctionUP
  MeasurableTotalBasic HilbertFormCompactness RealNormUP HomCompositionDeterminant FiniteNormMetricPolish
  VectorDaniellPairingMeasurability MeasureIntegralUniqueness RadialHolderExtensionPolar
  MeasureVectorIntegralUP MeasureVectorIntegralZero.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryActualTraceErrors.
From Giusti2003 Require Import BoundaryGradientMeanComparison BoundaryHessianDifferenceMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianCentredComparison.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (@is_measure_measurable_function R E HT mu (partial_function_total (f : E -> HT))).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation sub F L := (fun x : E => F x-L).
Local Notation assemble := (@giusti_10_61_assemble_gradient R m k).
Local Notation full F x := (\sum_(i < m) sq (F i) x).

Lemma giusti_10_39_shifted_column_comparison (U V Z : E -> H) (L : H) b d :
  (forall x, U x=V x+Z x) -> M U -> I (sq (sub V L)) b -> I (sq Z) d ->
  exists a, I (sq (sub U L)) a /\ a <= 2*(b+d).
Proof.
move=> hE hU hV hZ.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hL := @measurable_total_constant R E HT mu hm L.
have hA := @giusti_10_5_actual_field_difference_measurable R E H _ hH mu hm hSep U (fun _ => L) hU hL.
have hMeas := (@elliptic_total_l2_squared_integral R E mu H _ hH (sub U L) hm hA).1.
have hB := @real_total_integral_scale R E mu hm _ _ 2 (@real_total_integral_add R E mu hm _ _ _ _ hV hZ).
have hDom x : `|sq (sub U L) x| <= 2*(sq (sub V L) x+sq Z x).
  rewrite (ger0_norm (sqr_ge0 _)).
  have e0 : U x-L=V x-L+Z x by rewrite hE addrAC.
  have h0 := inner_norm_triangle hH (V x-L) (Z x).
  have hb0 := addr_ge0 (inner_norm_nonnegative hH (V x-L)) (inner_norm_nonnegative hH (Z x)).
  have h1 : sq (sub U L) x <= (NH (V x-L)+NH (Z x))^+2.
    by rewrite (ler_sqr (inner_norm_nonnegative hH _) hb0) e0.
  apply: le_trans h1 _.
  rewrite -subr_ge0.
  have e1 : 2*(sq (sub V L) x+sq Z x)-(NH (V x-L)+NH (Z x))^+2 =
    (NH (V x-L)-NH (Z x))^+2 by ring.
  by rewrite e1 sqr_ge0.
have [a [ha hCap]] := @real_total_dominated_integral R E mu hm _ _ _ hMeas hB hDom.
exists a; split=> //.
exact: le_trans (ler_norm _) hCap.
Qed.

Theorem giusti_10_39_centred_column_comparison mass (U V Z : E -> H) (K : 'I_m -> 'I_k -> R) b d :
  0 < mass -> mu setT=mass%:E ->
  (forall x, U x=V x+Z x) -> M U -> I (sq (sub V (assemble K))) b -> I (sq Z) d ->
  exists avg a, (forall i j, I (fun x => U x (e i) j) (avg i j*mass)) /\
    I (sq (sub U (assemble avg))) a /\ a <= 2*(b+d).
Proof.
move=> hm0 hmE hE hU hV hZ.
have [a [ha hCap]] := @giusti_10_39_shifted_column_comparison U V Z (assemble K) b d hE hU hV hZ.
have [avg [a0 [hAvg [hI hMin]]]] :=
  @giusti_10_27_gradient_mean_comparison R m k E mu hm U mass a (assemble K) hm0 hmE hU ha.
by exists avg,a0; split=> //; split; [exact: hI | exact: le_trans hMin hCap].
Qed.

Lemma giusti_10_39_shifted_column_measurable (U : E -> H) (L : H) :
  M U -> M (sub U L).
Proof.
move=> hU.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
exact: (@giusti_10_5_actual_field_difference_measurable R E H _ hH mu hm hSep U (fun _ => L) hU
  (@measurable_total_constant R E HT mu hm L)).
Qed.

Lemma giusti_10_39_hessian_column_moments (U : 'I_m -> E -> H) a :
  (forall i, M (U i)) -> I (fun x => full U x) a ->
  exists b, (forall i, I (sq (U i)) (b i)) /\ (\sum_i b i)=a.
Proof.
move=> hU ha.
have hEach i : exists b, I (sq (U i)) b.
  have hM := (@elliptic_total_l2_squared_integral R E mu H _ hH (U i) hm (hU i)).1.
  have hBound x : `|sq (U i) x| <= full U x.
    rewrite (ger0_norm (sqr_ge0 _)) (bigD1 i) //= lerDl.
    by apply: sumr_ge0=> j _; exact: sqr_ge0.
  have [b [hb _]] := @real_total_dominated_integral R E mu hm _ _ _ hM ha hBound.
  by exists b.
have [b hb] := choice hEach.
exists b; split; first exact: hb.
have h := @elliptic_finite_test_integrals_sum R E mu hm 'I_m (fun i => sq (U i)) b hb.
exact: EFin_inj (measure_integral_unique h ha).
Qed.

Theorem giusti_10_39_centred_hessian_comparison mass (U V Z : 'I_m -> E -> H)
    (K : 'I_m -> 'I_m -> 'I_k -> R) b d :
  0 < mass -> mu setT=mass%:E ->
  (forall i x, U i x=V i x+Z i x) ->
  (forall i, M (U i)) -> (forall i, M (V i)) -> (forall i, M (Z i)) ->
  I (fun x => full (fun i => sub (V i) (assemble (K i))) x) b ->
  I (fun x => full Z x) d ->
  exists avg a, (forall i l j, I (fun x => U i x (e l) j) (avg i l j*mass)) /\
    I (fun x => full (fun i => sub (U i) (assemble (avg i))) x) a /\ a <= 2*(b+d).
Proof.
move=> hm0 hmE hE hU hV hZ hb hd.
have [bv [hbv eb]] := @giusti_10_39_hessian_column_moments (fun i => sub (V i) (assemble (K i))) b
  (fun i => @giusti_10_39_shifted_column_measurable (V i) (assemble (K i)) (hV i)) hb.
have [dz [hdz ed]] := @giusti_10_39_hessian_column_moments Z d hZ hd.
have hComp i := @giusti_10_39_centred_column_comparison mass (U i) (V i) (Z i) (K i) (bv i) (dz i)
  hm0 hmE (hE i) (hU i) (hbv i) (hdz i).
have hEach i : exists z : (('I_m -> 'I_k -> R)*R)%type,
    (forall l j, I (fun x => U i x (e l) j) (z.1 l j*mass)) /\
    I (sq (sub (U i) (assemble z.1))) z.2 /\ z.2 <= 2*(bv i+dz i).
  have [avg [a [hM [ha hA]]]] := hComp i.
  by exists (avg,a).
have [p hp] := choice hEach.
exists (fun i => (p i).1),(\sum_i (p i).2); split; first by move=> i; exact: (hp i).1.
split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m
    (fun i => sq (sub (U i) (assemble (p i).1))) _ (fun i => (hp i).2.1)).
rewrite -eb -ed -big_split mulr_sumr.
by apply: ler_sum=> i _; exact: (hp i).2.2.
Qed.
End BoundaryHessianCentredComparison.
