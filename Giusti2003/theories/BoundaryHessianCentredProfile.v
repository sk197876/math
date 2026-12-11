(** Giusti (2003), section 10.3, Theorem 10.13, p. 366.
    Assemble the actual centred quadratic Hessian moment on
    half-cubes. It is the function of radius in the argument
    from Lemma 7.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP Hom SymmetricForms SymmetricOperatorNorm EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP
  AdmissibleDeformationRectifiableRestriction FiniteBorelProductRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar BorelFunctionUP RealMetricBackground
  EllipticSystemForms EllipticFiniteTestIntegrals RealPower RealPowerDivision RealPowerNaturalHausdorff.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryMatchingTraceSubtraction BoundaryHessianCoefficientContraction
  BoundaryVariableHessianDecay BoundaryCampanatoFrozenIteration
  BoundaryCampanatoMeanMonotonicity BoundaryGradientMeanComparison.
From Federer Require Import MeasureIntegralGraphEquivalence RestrictedFunctionMeasurability.
From Giusti2003 Require Import DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianCentredProfile.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu s := (measure_restrict Leb (Q s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (Q s)).
Local Notation I s f b := (is_measure_integral (mu s) (real_total_integrand f) b%:E).
Local Notation MF s T f := (is_measure_measurable_function (mu s) (partial_function_total (f : E -> T))).
Local Notation MY s f b := (MF s YT f /\ I s (fun x => (NY (f x))^+2) b).
Local Notation MH s f b := (MF s HT f /\ I s (fun x => (NH (f x))^+2) b).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation e := (@coordinate_basis R m).
Local Notation col F l j := (fun x => F x (e l) j).
Local Notation D2 s F G := (forall i l j, has_weak_derivative (qi s)
  (gt_one_coordinate_multiindex i) (col F l j) (col (G i) l j)).
Local Notation Htrace := (@giusti_10_32_flat_trace R n k).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun s : R^o => Num.norm s)).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).
Local Notation mass s := (s*(2*s)^+n).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean s G avg := (forall i l j, I s (col (G i) l j) (avg i l j*mass s)).
Local Notation centered G avg := (fun i x => G i x-build (avg i)).
Local Notation Cm F s b := (@giusti_10_13_half_cube_centred_moment R n k F s b).

Variables (outer : R) (G : 'I_m -> X -> H) (b0 : 'I_m -> R).
Hypotheses (hOuter : 0 < outer) (hG : forall i, MH outer (G i) (b0 i)).

Theorem giusti_10_13_half_cube_hessian_centred_profile :
  exists (phi : R -> R) (avg : R -> 'I_m -> 'I_m -> 'I_k -> R)
    (b : R -> 'I_m -> R),
    (forall r, 0 < r -> 0 <= phi r) /\
    (forall r t, 0 < t -> t <= r -> phi t <= phi r) /\
    forall r, 0 < r -> r <= outer ->
      mean r G (avg r) /\
      (forall i, I r (fun x => (NH (centered G (avg r) i x))^+2) (b r i)) /\
      I r (sq (centered G (avg r))) (phi r) /\ phi r = \sum_i b r i /\
      phi r <= \sum_i b0 i.
Proof.
pose cap (s : R) := Order.min s outer.
have hCap s : cap s <= outer by rewrite /cap ge_min lexx orbT.
have hCap0 s (hs : 0 < s) : 0 < cap s by rewrite /cap lt_min hs hOuter.
have hCapE s (hs : s <= outer) : cap s=s by rewrite /cap min_l.
pose P := ('I_m -> ('I_m -> 'I_k -> R) * R)%type.
have hData s : exists c : P, 0 < s ->
    forall i, (forall l j, I (cap s) (col (G i) l j) ((c i).1 l j*mass (cap s))) /\
      I (cap s) (fun x => (NH (G i x-build (c i).1))^+2) (c i).2 /\
      (c i).2 <= b0 i.
  case: (ltP 0 s)=> hs; last by exists (fun _ => (fun _ _=> 0,0))=> [].
  have hSub := @giusti_10_7_half_cube_nested R n (cap s) outer (hCap s).
  have hs0 := hCap0 s hs.
  have [hMeas hVol] := @giusti_10_7_half_cube_volume R n (cap s) hs0.
  have hMassE : mu (cap s) setT = (mass (cap s))%:E by rewrite /measure_restrict setIT hVol.
  have hMass : 0 < mass (cap s) := mulr_gt0 hs0 (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hs0)).
  have hEach i : exists c : ('I_m -> 'I_k -> R) * R,
      (forall l j, I (cap s) (col (G i) l j) (c.1 l j*mass (cap s))) /\
      I (cap s) (fun x => (NH (G i x-build c.1))^+2) c.2 /\ c.2 <= b0 i.
    have [hF [d [hd hB]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
      (Q outer) (Q (cap s)) hSub hMeas (G i) (b0 i) (hG i).1 (hG i).2.
    have hd0 : I (cap s) (fun x => (NH (G i x-0))^+2) d.
      by apply: (measure_integral_graph_equivalent _ hd)=> x z; rewrite !real_total_integrand_graph subr0.
    have [p [q [hp [hq hQ]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu (cap s))
      (hm (cap s)) (G i) (mass (cap s)) d 0 hMass hMassE hF hd0.
    by exists (p,q); split=> //; split; [exact: hq | exact: le_trans hQ hB].
  by have [c hc] := choice hEach; exists c.
have [c hc] := choice hData.
pose avg s i := (c s i).1.
pose b s i := (c s i).2.
pose phi s := \sum_i b s i.
exists phi,avg,b.
have hM s i (hs : 0 < s) : Cm (G i) (cap s) (b s i).
  exists (avg s i); exact: (conj (hc s hs i).1 (hc s hs i).2.1).
split.
- move=> s hs; apply: sumr_ge0=> i _.
  have hi := @total_integral_nonnegative R E (mu (cap s)) _ _ (hm (cap s))
    (fun x => sqr_ge0 (NH (centered G (avg s) i x))) (hc s hs i).2.1.
  by rewrite lee_fin in hi.
split.
- move=> r t ht htr.
  have hr := lt_le_trans ht htr.
  have hSub : cap t <= cap r.
    rewrite {2}/cap le_min; apply/andP; split; last exact: hCap.
    have h : cap t <= t by rewrite /cap ge_min lexx.
    exact: le_trans h htr.
  have hRSub := @giusti_10_7_half_cube_nested R n (cap r) outer (hCap r).
  apply: ler_sum=> i _.
  have hm0 := @measurable_function_for_restricted_measure R E HT (mu outer) (hm outer)
    (Q (cap r)) _ (hG i).1.
  rewrite (@measure_restrict_nested_subset R E Leb (Q outer) (Q (cap r)) hRSub) in hm0.
  have [d [hd hD]] := @giusti_10_13_half_cube_centred_moment_monotone R n k (G i)
    (cap r) (cap t) (b r i) (hCap0 t ht) hSub hm0 (hM r i hr).
  have eD := @giusti_10_13_half_cube_centred_moment_unique R n k (G i) (cap t)
    (b t i) d (hCap0 t ht) (hM t i ht) hd.
  by rewrite eD.
move=> r hr hro.
have hm0 i := hc r hr i.
rewrite (hCapE r hro) in hm0.
split; first by move=> i; exact: (hm0 i).1.
split; first by move=> i; exact: (hm0 i).2.1.
split.
- exact: (@elliptic_finite_test_integrals_sum R E (mu r) (hm r) 'I_m _ _
    (fun i => (hm0 i).2.1)).
split; first by [].
by apply: ler_sum=> i _; exact: (hm0 i).2.2.
Qed.
End BoundaryHessianCentredProfile.
