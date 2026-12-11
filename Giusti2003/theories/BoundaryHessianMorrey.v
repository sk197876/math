(** Giusti (2003), section 10.3, Theorem 10.11, p. 365.
    The flat-boundary local estimate in (10.52). Take the actual
    quadratic Hessian moment as the increasing function of radius
    in the proof from (10.44) and Lemma 7.3. *)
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
  BoundaryVariableHessianDecay BoundaryCampanatoFrozenIteration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianMorrey.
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
Variables (A : X -> form) (A0 : form) (omega : R -> R).
Variables (outer beta c M eta : R).
Hypotheses (hBeta : 0 < beta) (hDim : beta < m%:R) (hOuter : 0 < outer).
Hypotheses (hA : forall p q, is_borel_function
  (fun x : E => (elliptic_form_value (A x) p q : real_line_metric R)))
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A0 (rank v w) (rank v w))
  (hM : 0 < M) (hA0 : (op A0 <= M%:E)%E)
  (hEta : 0 < eta) (hEta1 : eta < 1).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    (op (A0-A x)%R <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> omega s^+2 <= eps).

Theorem giusti_10_11_half_cube_hessian_morrey :
  exists r0 C0 : R, 0 < r0 /\ r0 < outer /\ 0 <= C0 /\
  forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H)
    (b0 : 'I_m -> R) B,
    Htrace u F -> D2 outer F G ->
    measure_almost_everywhere (mu outer)
      [set x : E | g x = -contract (A x) (fun i => G i x)] ->
    (forall i, MH outer (G i) (b0 i)) -> 0 <= B ->
    (forall s, 0 < s -> s < outer -> exists q, MY s g q /\ q <= B*real_power s beta) ->
    forall t, 0 < t -> t < r0 -> exists b,
      I t (sq G) b /\ 0 <= b <= C0*((\sum_i b0 i)+B)*real_power t beta.
Proof.
have [C [hC hDecay]] := @giusti_10_44_half_cube_variable_hessian_decay R n k
  A A0 c hA hc hRank M hM hA0 eta hEta hEta1.
have [radius [K [hRad [hRadOut hIter]]]] :=
  @giusti_10_11_decay_from_frozen_comparison R omega C m%:R beta outer
    hC hBeta hDim hOuter hMod.
pose r0 := radius/2.
have hr0 : 0 < r0 by rewrite /r0 divr_gt0 // ltr0n.
have hrRad : r0 < radius by rewrite /r0; lra.
have hrOut := lt_le_trans hrRad hRadOut.
pose w := (real_power r0 beta)^-1.
have hw : 0 <= w by rewrite /w invr_ge0; exact: real_power_nonnegative.
pose C0 := Num.norm K*(w+C).
have hC0 := mulr_ge0 (normr_ge0 K) (addr_ge0 hw hC).
exists r0,C0; split; first exact hr0.
split; first exact hrOut.
split; first exact hC0.
move=> u g F G b0 B hTrace hW hEq hG hB hLoad.
have hB0 i : 0 <= b0 i.
  have hi := @total_integral_nonnegative R E (mu outer) _ _ (hm outer)
    (fun x => sqr_ge0 (NH (G i x))) (hG i).2.
  by rewrite lee_fin in hi.
pose cap (s : R) := Order.min s outer.
have hCap s : cap s <= outer by rewrite /cap ge_min lexx orbT.
have hCap0 s (hs : 0 < s) : 0 < cap s by rewrite /cap lt_min hs hOuter.
have hCapE s (hs : s <= outer) : cap s=s by rewrite /cap min_l.
have hData s : exists b : 'I_m -> R, 0 < s ->
    forall i, MH (cap s) (G i) (b i) /\ b i <= b0 i.
  case: (ltP 0 s)=> hs; last by exists (fun _ => 0)=> [].
  have hSub := @giusti_10_7_half_cube_nested R n (cap s) outer (hCap s).
  have [hMeas _] := @giusti_10_7_half_cube_volume R n (cap s) (hCap0 s hs).
  have hEach i := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q outer) (Q (cap s))
    hSub hMeas (G i) (b0 i) (hG i).1 (hG i).2.
  have hExists i : exists b, MH (cap s) (G i) b /\ b <= b0 i.
    have [hF [d [hd hBD]]] := hEach i.
    by exists d.
  have [b hb] := choice hExists.
  by exists b.
have [b hb] := choice hData.
pose phi s := \sum_i b s i.
have hSquare s (hs : 0 < s) : I (cap s) (sq G) (phi s).
  exact: (@elliptic_finite_test_integrals_sum R E (mu (cap s)) (hm (cap s)) 'I_m _ _
    (fun i => (hb s hs i).1.2)).
have hPos s (hs : 0 < s) : 0 <= phi s.
  have hSq0 x : 0 <= sq G x by apply: sumr_ge0=> i _; exact: sqr_ge0.
  have h := @total_integral_nonnegative R E (mu (cap s)) _ _ (hm (cap s)) hSq0 (hSquare s hs).
  by rewrite lee_fin in h.
have hMono s t : 0 < t -> t <= s -> phi t <= phi s.
  move=> ht hts.
  have hs := lt_le_trans ht hts.
  have hts0 : cap t <= cap s.
    rewrite {2}/cap le_min; apply/andP; split; last exact: hCap.
    have ht0 : cap t <= t by rewrite /cap ge_min lexx.
    exact: le_trans ht0 hts.
  have hSub := @giusti_10_7_half_cube_nested R n (cap t) (cap s) hts0.
  have [hMeas _] := @giusti_10_7_half_cube_volume R n (cap t) (hCap0 t ht).
  apply: ler_sum=> i _.
  have [_ [d [hd hD]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q (cap s)) (Q (cap t))
    hSub hMeas (G i) (b s i) (hb s hs i).1.1 (hb s hs i).1.2.
  by have eD := EFin_inj (measure_integral_unique (hb t ht i).1.2 hd); rewrite eD.
have hEqlocal s : s <= outer ->
    measure_almost_everywhere (mu s) [set x : E | g x = -contract (A x) (fun i => G i x)].
  move=> hs.
  have h0 := @measure_restrict_almost_everywhere R E (mu outer) (hm outer) (Q s) _ hEq.
  by rewrite (@measure_restrict_nested_subset R E Leb (Q outer) (Q s)
    (@giusti_10_7_half_cube_nested R n s outer hs)) in h0.
have hWlocal s (hs : 0 < s) : s <= outer -> D2 s F G.
  move=> hS i l j.
  exact: (@giusti_10_3_weak_derivative_restrict R m (Q s) (Q outer)
    (qi s) (qi outer) (@giusti_10_7_half_cube_nested R n s outer hS)
    1%N (gt_one_coordinate_multiindex i) _ _ (hW i l j)).
have hStep s t : 0 < t -> t <= s -> s < outer ->
    phi t <= C*(real_power (t/s) m%:R+omega s^+2)*phi s+(C*B)*real_power s beta.
  move=> ht hts hso.
  have hs := lt_le_trans ht hts.
  have hts0 := ltW (le_lt_trans hts hso).
  have hF0 i := (hb s hs i).1.
  rewrite (hCapE s (ltW hso)) in hF0.
  have [q [hq hQ]] := hLoad s hs hso.
  have [v [hv hV]] := @hDecay s t (omega s) hs ht hts (@hOmega s hs hso) (@hFreeze s hs hso)
    u g F G q (b s) hTrace hq (@hEqlocal s (ltW hso)) (@hWlocal s hs (ltW hso)) hF0.
  have hv0 := hSquare t ht.
  rewrite (hCapE t hts0) in hv0.
  have eV := EFin_inj (measure_integral_unique hv0 hv).
  rewrite eV.
  have hp0 : 0 <= t/s := divr_ge0 (ltW ht) (ltW hs).
  have hP := esym (@real_power_natural_exponent R (t/s) m hp0).
  rewrite hP in hV.
  apply: le_trans hV _.
  have e0 : C*((real_power (t/s) m%:R+omega s^+2)*phi s+B*real_power s beta) =
      C*(real_power (t/s) m%:R+omega s^+2)*phi s+(C*B)*real_power s beta by ring.
  rewrite -e0.
  exact: (@ler_wpM2l R C hC _ _ (lerD (lexx _) hQ)).
move=> t ht htr0.
have hTal := ltW (lt_trans htr0 hrOut).
have hT := hSquare t ht.
rewrite (hCapE t hTal) in hT.
exists (phi t); split; first exact hT.
apply/andP; split; first exact: hPos.
have h := hIter phi (C*B) (mulr_ge0 hC hB) hPos hMono hStep r0 t ht htr0 hrRad.
rewrite (@real_power_division R t r0 beta (ltW ht) hr0) in h.
have hPhi0 : phi r0 <= \sum_i b0 i by apply: ler_sum=> i _; exact: (hb r0 hr0 i).2.
pose d := real_power t beta.
have hd : 0 <= d := real_power_nonnegative t beta.
have e0 : K*(d*w*phi r0+C*B*d) = K*(w*phi r0+C*B)*d by ring.
rewrite -/d -/w e0 in h.
apply: le_trans h _.
have hsum : 0 <= \sum_i b0 i by apply: sumr_ge0=> i _; exact: hB0.
have hp : 0 <= w*phi r0+C*B := addr_ge0 (mulr_ge0 hw (hPos r0 hr0)) (mulr_ge0 hC hB).
have hBudget : w*phi r0+C*B <= (w+C)*((\sum_i b0 i)+B).
  apply: le_trans (lerD (ler_wpM2l hw hPhi0) (lexx _)) _.
  rewrite mulrDl !mulrDr.
  have h1 := mulr_ge0 hw hB.
  have h2 := mulr_ge0 hC hsum.
  lra.
apply: (@ler_wpM2r R d hd).
apply: le_trans (@ler_wpM2r R (w*phi r0+C*B) hp _ _ (ler_norm K)) _.
have hFinal := @ler_wpM2l R (Num.norm K) (normr_ge0 K) _ _ hBudget.
by move: hFinal; rewrite /C0 mulrA.
Qed.
End BoundaryHessianMorrey.
