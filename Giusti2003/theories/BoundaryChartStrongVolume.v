(** Giusti (2003), (10.10) and the regular-boundary part of
    Theorem 10.13. Identify the contraction in (10.44) with
    the signed volume datum and the differentiated chart
    coefficient term. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP HilbertFormCompactness
  Hom SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator CurrentMapDifferential
  NormDifferentialUP MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP TotalScalarLpUP RealSubsetIntegralAgreement.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BoundaryChartEnergyIntegral
  BoundaryVolumeCoordinateEquation BoundaryStrongEquation BoundaryHessianCoefficientContraction DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryChartVolumeLowerOrder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartStrongVolume.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation Form := (S_m H R^o 2).
Variable r : R.
Hypothesis hr : 0 < r.
Variable A : Form.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation DC := (@current_map_differential R m m strip chart).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r DC (fun _ => A)).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hUM : measure_measurable Leb U.
Variable C : X -> Form.
Hypothesis eC : forall x, U x -> C x=Aflat x.
Variable K : set E.
Hypotheses (hK : compact K) (hStrip : K `<=` strip) (hUK : U `<=` K).
Variables (M L mass : R).
Hypotheses (hM : 0 <= M) (hL : 0 <= L) (hm0 : 0 <= mass) (hmE : mu setT=mass%:E)
  (hBound : forall x, U x -> (op (C x) <= M%:E)%E)
  (hVar : forall x y, U x -> U y -> (op (C x-C y)%R <= (L*NX (x-y))%:E)%E).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation assemble := (@giusti_10_61_assemble_gradient R m k).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).

Theorem giusti_10_13_chart_strong_volume_equation :
  exists (P : X -> Hom H Y) B0 L0, 0 <= B0 /\ 0 <= L0 /\
    (forall F, NY (P 0 F) <= B0*NH F) /\
    (forall x y F, K x -> K y -> NY (P y F-P x F) <= L0*NX (y-x)*NH F) /\
    forall (F : X -> H) (g : X -> Y) (W : 'I_m -> 'I_m -> 'I_k -> X -> R),
      (forall i j, LP (fun x => F x (e i) j)) ->
      (forall i l j, LP (W i l j) /\ @has_weak_derivative R m U hU 1%N
        (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) ->
      (forall phi, is_elliptic_system_test U phi -> exists s : R,
        I (fun x => elliptic_form_value (C x) (F x) (D phi x)) s /\ I (fun x => dot (g x) (phi x)) s) ->
      measure_almost_everywhere mu [set x : E |
        g x + P x (F x) = -contract (C x) (fun i => assemble (fun l j => W i l j x))].
Proof.
have [P [B0 [L0 [hB0 [hL0 [hAt0 [hLip hP]]]]]]] :=
  @giusti_10_13_chart_volume_lower_order R n k r hr A U hU C eC K hK hStrip hUK.
exists P,B0,L0; split=> //; split=> //; split=> //; split=> //.
move=> F g W hF hW hg.
have hEq := @giusti_10_3_coordinate_volume_equation R m k U hU hUM C F g hg.
have eG : forall j x, (-g x) j = -(g x j) by move=> j x; rewrite ffunE.
have h := @giusti_10_10_strong_equation_of_weak_derivatives R n k U hU hUM 2 mass
  ltac:(by rewrite ltr1n) hm0 hmE C (fun x => -g x) F W M L hM hL hBound hVar hF hW.
have h0 := h ltac:(
  move=> j th;
  have [s [hs hV]] := hEq j th;
  exists s; split; last exact hV;
  apply: (@real_subset_integral_agreement R E Leb U _ _ _ _ hs)=> x hx;
  by rewrite eG).
have [d [_ [hd hEquation]]] := h0.
have hIdentity := @hP d F hd.
have hBoth := @measure_almost_everywhere_and R E mu hm _ _ hEquation hIdentity.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hBoth)=> x [hDu hLower].
apply/ffunP=> j.
have e0 : (-contract (C x) (fun i => assemble (fun l o => W i l o x))) j =
    -(contract (C x) (fun i => assemble (fun l o => W i l o x)) j) by rewrite ffunE.
rewrite e0 ffunE giusti_10_44_hessian_contraction_coordinates !pair_bigA.
have e1 : (\sum_(q : [the finType of ('I_m * 'I_m * 'I_k)%type])
    elliptic_coefficient (C x) q.1.1 j q.1.2 q.2 *
      assemble (fun l o => W q.1.1 l o x) (e q.1.2) q.2) =
    \sum_(q : [the finType of ('I_m * 'I_m * 'I_k)%type])
      elliptic_coefficient (C x) q.1.1 j q.1.2 q.2*W q.1.1 q.1.2 q.2 x.
  by apply: eq_bigr=> q _; rewrite giusti_10_61_assembled_gradientE.
rewrite e1 (hDu j) eG (hLower j).
by rewrite opprB opprK addrC.
Qed.
End BoundaryChartStrongVolume.
