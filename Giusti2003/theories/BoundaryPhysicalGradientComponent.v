(** Giusti (2003), section 8.5 and Theorem 10.3. Apply the
    inverse chart to a component of the flattened gradient, and
    estimate the weak derivative of the recovered physical component. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP Hom CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartEnergyIntegral BoundaryWeakDerivativeAgreement BoundaryTangentialGradientMoment
  BoundaryChartPullbackLp.
From Giusti2003 Require Import BoundaryChartScalarChainRule BoundaryChartScalarWeakGlobal BoundaryChartGradientReconstruction
  BoundaryPhysicalGradientProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPhysicalGradientComponent.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Variables (U P : set T).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E))
  (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPS : P `<=` small) (hStrip : small `<=` strip)
  (hPM : measure_measurable Leb (P : set E)) (hV : chart @` P = U).
Local Notation mu Q := (measure_restrict Leb (Q : set E)).
Local Notation hm Q := (measure_restrict_is_measure hLeb (Q : set E)).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).
Variable C : R.
Hypotheses (hC : 0 <= C) (hDb : forall x i j, P x -> Num.norm (D x (e i) j) <= 3)
  (hDl : forall x y i j, P x -> P y -> Num.norm (D x (e i) j-D y (e i) j) <= C*NX (x-y)).
Variable F : X -> H.
Local Notation Push := (@giusti_8_5_chart_gradient R n k r D F).
Variable j : 'I_k.
Local Notation f l := (fun x => Push x (e l) j).
Variable W : 'I_m -> 'I_m -> X -> R.
Variables b0 b1 : R.
Hypotheses (hF : forall l, L (mu U) (f l) /\ (N (mu U) (f l))^+2 <= b0)
  (hW : forall i l, L (mu U) (W i l) /\
    @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) (f l) (W i l) /\
    (N (mu U) (W i l))^+2 <= b1).

Theorem giusti_10_3_physical_gradient_component i l :
  exists w : X -> R, L (mu P) w /\
    @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w /\
    exists b, I (mu P) (fun x => (w x)^+2) b /\
      0 <= b <= 2*(m%:R)^+2*(9*(9* m%:R*b1)+C^+2*b0).
Proof.
have eConst (z : R) : (\sum_(q < m) z) = m%:R * z by rewrite sumr_const card_ord mulr_natl.
have hVU : chart @` P `<=` U by rewrite hV.
pose a q x := D x (e l) q.
pose u q x := f q (chart x).
have hOne q : exists w b, L (mu P) (u q) /\ L (mu P) w /\
    @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (u q) w /\
    I (mu P) (fun x => (w x)^+2) b /\ b <= 9* m%:R*b1.
  have [hUq [hL [[b [hb hB]] hWeak]]] :=
    @giusti_10_3_chart_weak_scalar_pullback R n r hr U P hU hUM hP hPS hStrip hPM hVU
      mass hm0 hmE (f q) (fun s => W s q) (hF q).1
      (fun s => conj (hW s q).1 (hW s q).2.1) i.
  exists (fun x : X => @euclidean_inner_product R m ([ffun l0 => W l0 q (chart x)] : X)
    (@giusti_10_3_chart_direction R n r i x)),b.
  split; first exact: hUq.
  split; first exact: hL.
  split; first exact: hWeak.
  split; first exact: hb.
  have hSum : (\sum_s (N (mu U) (W s q))^+2) <= m%:R*b1.
    rewrite -eConst.
    by apply: ler_sum=> s _; exact: (hW s q).2.2.
  have e0 : 9* m%:R*b1 = 9*(m%:R*b1) by ring.
  rewrite e0; exact: le_trans (andP hB).2 (@ler_wpM2l R 9 (ler0n R 9) _ _ hSum).
have hPair q : exists p : (X -> R)*R,
    L (mu P) (u q) /\ L (mu P) p.1 /\
    @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (u q) p.1 /\
    I (mu P) (fun x => (p.1 x)^+2) p.2 /\ p.2 <= 9* m%:R*b1.
  by have [w [b h]] := hOne q; exists (w,b).
have [p hp] := choice hPair.
have hPull q : N (mu P) (u q) = N (mu U) (f q).
  have h := @giusti_10_3_chart_pullback_scalar_lp R n r hr P hPS (f q).
  by rewrite hV in h; exact: (h (hF q).1).2.
pose t q := (N (mu P) (u q))^+2.
have ht q : I (mu P) (fun x => (u q x)^+2) (t q).
  exact: (@giusti_10_3_scalar_lp_quadratic_moment R E (mu P) (hm P) _ (hp q).1).1.
have [v [hv [hDer [b [hb hB]]]]] :=
  @giusti_10_3_physical_gradient_product_sum R m P hP hPM mass hm0 hmE i 'I_m a u
    (fun q => (p q).1) 3 C (ler0n R 3) hC (fun q x hx => @hDb x l q hx)
    (fun q x y hx hy => @hDl x y l q hx hy) (fun q => (p q).2) t
    (fun q => conj (hp q).1 (conj (hp q).2.1 (hp q).2.2.1))
    (fun q => conj (hp q).2.2.2.1 (ht q)).
exists v; split=> //; split.
- apply: (@giusti_10_3_weak_derivative_almost_agreement R m P hP hPM 1%N
    (gt_one_coordinate_multiindex i) (fun x => \sum_q a q x*u q x) (fun x => F x (e l) j) v v hDer).
  - apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
    change ((\sum_q a q x*u q x) = F x (e l) j).
    symmetry; exact: (@giusti_10_3_physical_gradient_coordinate R n k r hr F x l j (@hStrip x (@hPS x hx))).
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x _; reflexivity.
exists b; split=> //.
have /andP[hb0 hbB] := hB.
rewrite hb0; apply: le_trans hbB _.
have hsB : (\sum_q (p q).2) <= m%:R*(9* m%:R*b1).
  rewrite -eConst.
  by apply: ler_sum=> q _; exact: (hp q).2.2.2.2.
have htB : (\sum_q t q) <= m%:R*b0.
  rewrite -eConst.
  by apply: ler_sum=> q _; rewrite /t hPull; exact: (hF q).2.
have e3 : (3:R)^+2=9 by rewrite expr2 -natrM.
have e0 : 2*(m%:R)^+2*(9*(9* m%:R*b1)+C^+2*b0) =
    2* m%:R*(9*(m%:R*(9* m%:R*b1))+C^+2*(m%:R*b0)) by ring.
rewrite e0 e3 card_ord.
apply: ler_wpM2l; first exact: mulr_ge0 (ler0n R 2) (ler0n R m).
exact: lerD (@ler_wpM2l R 9 (ler0n R 9) _ _ hsB) (@ler_wpM2l R (C^+2) (sqr_ge0 _) _ _ htB).
Qed.
End BoundaryPhysicalGradientComponent.
