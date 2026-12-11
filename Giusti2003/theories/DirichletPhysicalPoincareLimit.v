(** Giusti (2003), section 10.2, proof of (10.33).
    Pass the test Poincaré inequality to the quadratic limits
    of the compact Dirichlet approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities Hom FiniteCoordinates
  EllipticSystemForms CurrentMapDifferential
  EuclideanBallVolume RealPower HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  TopologicalBorel MeasurableFunctionUP PartialFunctionBasic VectorDaniellHypotheses
  ExtendedRealOrderLimit RealScalarOrderLimits RadialHolderExtensionPolar.
From Giusti2003 Require Import DirichletPhysicalTestPoincare DirichletQuadraticNormPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPhysicalPoincareLimit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Hypotheses (hSepY : is_separable_normed_space (inner_norm_real_norm hY))
  (hSepH : is_separable_normed_space (inner_norm_real_norm hH)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Hypothesis hB : borel_set (U : set E).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation SY f a := (M YT f /\ Int (fun x => (NY (f x))^+2) a).
Local Notation SH f a := (M HT f /\ Int (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable mass : R.
Hypotheses (hDim : (0 < m)%N) (hMass : 0 < mass) (hVol : Leb U = mass%:E).
Local Notation rho := (real_power (mass/(@euclidean_unit_ball_volume R m)) (m%:R)^-1).

Theorem giusti_10_33_physical_poincare_at_limit
    (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) a b (a_j b_j : nat -> R) :
  SY u a -> SH F b ->
  (forall j, is_elliptic_system_test U (theta j)) ->
  (forall j, SY (fun x => theta j x-u x) (a_j j)) ->
  (forall j, SH (fun x => D (theta j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j -> a <= rho^+2*b.
Proof.
move=> hu hF hTheta ha hb hLa hLb.
have hEach j : exists s t, SY (theta j) s /\ SH (D (theta j)) t /\ Num.sqrt s <= rho*Num.sqrt t.
  have [hmY [hmH [s [t [hs [ht [_ [_ hP]]]]]]]] :=
    @giusti_10_33_physical_test_poincare R m k U hU hB mass hDim hMass hVol (theta j) (hTheta j).
  by exists s,t; split; first exact (conj hmY hs); split; first exact (conj hmH ht).
have [s hS] := choice hEach.
have [t ht] := choice hS.
have hSqrtA := @giusti_10_35_total_hilbert_quadratic_limit R E Y _ hY hSepY mu hm
  u a theta s a_j hu (fun j => (ht j).1) ha hLa.
have hSqrtB := @giusti_10_35_total_hilbert_quadratic_limit R E H _ hH hSepH mu hm
  F b (fun j => D (theta j)) t b_j hF (fun j => (ht j).2.1) hb hLb.
have hRight := @real_scalar_order_limit R _ _ rho hSqrtB.
have hCmp : Num.sqrt a <= rho*Num.sqrt b.
  case: (leP (Num.sqrt a) (rho*Num.sqrt b))=> // hBad.
  exfalso.
  pose mid := (Num.sqrt a+rho*Num.sqrt b)/2.
  have hLow : ((rho*Num.sqrt b)%:E < mid%:E)%E by rewrite lte_fin /mid; lra.
  have hHigh : (mid%:E < (Num.sqrt a)%:E)%E by rewrite lte_fin /mid; lra.
  have [j hj] := hSqrtA.1 _ hHigh.
  have [l hl] := hRight.2 _ hLow.
  have hLeft := hj (maxn j l) (leq_maxl j l).
  have hRight' := hl (maxn j l) (leq_maxr j l).
  rewrite lte_fin in hLeft hRight'.
  by have := lt_trans (lt_le_trans hLeft (ht (maxn j l)).2.2) hRight'; rewrite ltxx.
have ha0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NY (u x))) hu.2.
have hb0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite lee_fin in ha0 hb0.
have hR : 0 <= rho := real_power_nonnegative _ _.
move: hCmp.
by rewrite -(ler_sqr (sqrtr_ge0 _) (mulr_ge0 hR (sqrtr_ge0 _))) exprMn !sqr_sqrtr.
Qed.
End DirichletPhysicalPoincareLimit.
