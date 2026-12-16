(** MK2, Lemma 6.16, pp. 21–22. Passing the mixed energy to the
    limit under the L² approximation of the comparison gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import InnerProductUP InnerNorm HilbertFormCompactness
  RealNormUP SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm
  EllipticSystemForms Bilinear
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  TotalScalarLpUP TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm
  ConjugateExponents LpConjugatePair TotalLpPairingBound
  TotalScalarLpClosure FunctionLatticeSeminormUP InnerNormInequalities
  MeasureExponentDomain MeasureLpNorm ExtendedPositivePower PartialNormPower
  PartialFunctionUP PartialFunctionPostcomposition RealPower RealPowerNaturalHausdorff
  SobolevSquareIntegral RadialHolderExtensionPolar MeasureIntegralComparison
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyL2Passage.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable Q : V -> V -> R.
Hypothesis hQ : is_inner_product Q.
Local Notation N := (inner_norm hQ).
Local Notation hN := (inner_norm_real_norm hQ).
Variables (mu : set X -> \bar R) (A : X -> S_m V R^o 2) (M : R).
Hypothesis hm : is_measure mu.
Hypothesis hM : 0 <= M.
Hypothesis hA : forall x,
  (@symmetric_operator_norm R V R^o N hN.1 (fun t : R^o => (`|t|)%R) 2 (A x)
    <= M%:E)%E.
Local Notation p := ((2:R)%:E).
Local Notation size F := (fun x => N (F x)).
Local Notation field F G := (fun x => elliptic_form_value (A x) (F x) (G x)).
Local Notation L2 F := (total_scalar_lp mu p (size F)).
Local Notation l2 F := (finite_total_scalar_lp_norm mu p (size F)).
Local Notation integral F G a := (is_measure_integral mu (real_total_integrand (field F G)) a%:E).

Local Lemma l2_pair : is_lp_conjugate_pair p p.
Proof.
left; exists (2:R).
have e : (2:R)-1 = 1 by ring.
by rewrite /finite_conjugate_exponent e divr1 ltr1n.
Qed.

(** The mixed energies tested in the proof of 6.16 are controlled by
    Hölder's inequality and the operator bound of the averaged Hessian. *)
Lemma mk2_6_16_mixed_energy_l2_bound (F G : X -> V) :
  L2 F -> L2 G ->
  is_measure_measurable_function mu (real_total_integrand (field F G)) ->
  exists a : R, integral F G a /\ `|a| <= M * l2 F * l2 G.
Proof.
move=> hF hG hMeas.
have [b [hInt hB]] := @total_lp_pairing_integral_bound R X mu hm p p (size F) (size G)
  l2_pair hF hG.
have hMaj := real_total_integral_scale hm M hInt.
have hBound x : `|field F G x| <= M * (N (F x) * N (G x)).
  rewrite mulrA.
  exact: (@elliptic_form_value_bound R V N hN (A x) M (hA x) (F x) (G x)).
have [a [ha hab]] := real_total_dominated_integral hm hMeas hMaj hBound.
exists a; split; first exact ha.
rewrite -mulrA.
apply: le_trans hab (ler_wpM2l hM _).
exact: le_trans (ler_norm b) hB.
Qed.

(** The continuity estimate for the mixed energy as the compact
    test gradient approaches the zero-trace comparison gradient. *)
Lemma mk2_6_16_mixed_energy_error (F F' G : X -> V) (b c : R) :
  L2 (fun x => F' x - F x) -> L2 G ->
  integral F G b -> integral F' G c ->
  `|c-b| <= M * l2 (fun x => F' x - F x) * l2 G.
Proof.
move=> hDiff hG hb hc.
have hErr := real_total_integral_subtract hm hc hb.
have he : (fun x => field F' G x - field F G x) = field (fun x => F' x - F x) G.
  by apply: funext=> x; rewrite (bilBl (elliptic_form_symmetric_bilinear (A x)).1).
rewrite he in hErr.
have [d [hd hB]] := mk2_6_16_mixed_energy_l2_bound hDiff hG hErr.1.
by rewrite (EFin_inj (measure_integral_unique hErr hd)).
Qed.

Theorem mk2_6_16_mixed_energy_limit (F : nat -> X -> V) (D G : X -> V) (v : nat -> R) b :
  (forall n, L2 (fun x => F n x - D x)) -> L2 G ->
  (forall n, integral (F n) G (v n)) -> integral D G b ->
  (forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
    l2 (fun x => F n x - D x) < e) ->
  forall e : R, 0 < e -> exists j, forall n, (j <= n)%N -> `|v n - b| < e.
Proof.
move=> hNorm hG hV hb hC e he.
have hNonneg : 0 <= l2 G.
  have h := @total_scalar_lp_norm_nonnegative R X mu hm p (size G) hG.1 hG.2.1.
  by rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ hG) lee_fin in h.
pose K := M * l2 G.
have hK0 : 0 <= K by exact: mulr_ge0 hM hNonneg.
have hK : 0 < K + 1 by have h := ler_ltD hK0 ltr01; rewrite addr0 in h.
have hE : 0 < e/(K+1) by rewrite divr_gt0.
have [j hj] := hC _ hE.
exists j=> n hn.
have h := mk2_6_16_mixed_energy_error (hNorm n) hG hb (hV n).
rewrite mulrAC -/K in h.
apply: le_lt_trans h _.
have hn0 : 0 <= l2 (fun x => F n x - D x).
  have [hp [hmf _]] := hNorm n.
  have h0 := @total_scalar_lp_norm_nonnegative R X mu hm p _ hp hmf.
  by rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ (hNorm n)) lee_fin in h0.
apply: le_lt_trans (ler_wpM2r hn0 (_ : K <= K+1)) _; first by rewrite lerDl.
have hc : (K+1)*(e/(K+1)) = e by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
by rewrite -[ltRHS]hc ltr_pM2l //; exact: hj.
Qed.
End EnergyL2Passage.

Section EnergyL2Norm.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable Q : V -> V -> R.
Hypothesis hQ : is_inner_product Q.
Local Notation N := (inner_norm hQ).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation two := ((2:R)%:E).
Local Notation size F := (fun x : X => N (F x)).
Local Notation L2 f := (total_scalar_lp mu two f).
Local Notation l2 f := (finite_total_scalar_lp_norm mu two f).

(** The norm limit used alongside the mixed-energy limit in 6.16.
    The triangle inequality here concerns the actual gradient fields. *)
Lemma mk2_6_16_gradient_norm_error (D D' : X -> V) :
  L2 (size D) -> L2 (size D') -> L2 (size (fun x => D' x - D x)) ->
  `|l2 (size D') - l2 (size D)| <= l2 (size (fun x => D' x - D x)).
Proof.
move=> hD hD' hDifference.
pose f := size D.
pose g := size D'.
pose h := size (fun x => D' x - D x).
have hTriangle a b : L2 a -> L2 b ->
    l2 (fun x => a x + b x) <= l2 a + l2 b.
  exact: (function_seminorm_triangle (@finite_total_scalar_lp_norm_laws R X mu hm two)).
have hTransfer a b : L2 a -> L2 b ->
    (forall x, 0 <= a x) -> (forall x, 0 <= b x) ->
    (forall x, a x <= b x + h x) ->
    l2 a <= l2 b + l2 h.
  move=> ha hb ha0 hb0 hab.
  apply: le_trans _ (hTriangle b h hb hDifference).
  apply: (@finite_total_scalar_lp_norm_order R X mu hm two a
    (fun x => b x + h x) ha (@total_scalar_lp_add R X mu hm two b h hb hDifference)).
  move=> x.
  rewrite (ger0_norm (ha0 x)) ger0_norm; first exact: hab.
  exact: addr_ge0 (hb0 x) (inner_norm_nonnegative hQ _).
have hg x : g x <= f x + h x.
  have e : D x + (D' x - D x) = D' x by rewrite addrCA subrr addr0.
  by rewrite /g -{1}e; exact: inner_norm_triangle.
have hf x : f x <= g x + h x.
  have e : D' x + - (D' x - D x) = D x by rewrite opprB addrCA subrr addr0.
  by rewrite /f -{1}e -[h x]inner_normN; exact: inner_norm_triangle.
have h0 (F : X -> V) x : 0 <= N (F x) := inner_norm_nonnegative hQ _.
have hi := hTransfer g f hD' hD (h0 D') (h0 D) hg.
have hj := hTransfer f g hD hD' (h0 D) (h0 D') hf.
rewrite ler_norml; apply/andP; split; lra.
Qed.

Theorem mk2_6_16_gradient_norm_limit (G : nat -> X -> V) (D : X -> V) :
  L2 (size D) -> (forall n, L2 (size (G n))) ->
  (forall n, L2 (size (fun x => G n x - D x))) ->
  (forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
    l2 (size (fun x => G n x - D x)) < e) ->
  forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
    `|l2 (size (G n)) - l2 (size D)| < e.
Proof.
move=> hD hG hDiff hConv e he.
have [j hj] := hConv e he.
exists j=> n hn.
exact: le_lt_trans (mk2_6_16_gradient_norm_error hD (hG n) (hDiff n)) (hj n hn).
Qed.
End EnergyL2Norm.

Section EnergyL2Coercivity.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable Q : V -> V -> R.
Hypothesis hQ : is_inner_product Q.
Local Notation N := (inner_norm hQ).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation two := ((2:R)%:E).
Local Notation L2 f := (total_scalar_lp mu two f).
Local Notation l2 f := (finite_total_scalar_lp_norm mu two f).

Local Lemma scalar_l2_square_integral (g : X -> R) :
  L2 g -> (forall x, 0 <= g x) ->
  is_measure_integral mu (real_total_integrand (fun x => (g x)^+2)) ((l2 g)^+2)%:E.
Proof.
move=> hg hg0.
have hPair : is_lp_conjugate_pair two two.
  left; exists (2:R).
  have e : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent e divr1 ltr1n.
have [a [ha _]] := @total_lp_pairing_integral_bound R X mu hm two two g g hPair hg hg.
have ha2 : is_measure_integral mu (real_total_integrand (fun x => (g x)^+2)) a%:E.
  by rewrite -[fun x : X => (g x)^+2]/(fun x : X => g x*g x).
have ha0 : 0 <= a.
  rewrite -lee_fin.
  exact: (@total_integral_nonnegative R X mu (fun x => (g x)^+2) a%:E hm
    (fun x => sqr_ge0 (g x)) ha2).
pose N0 (y : R) := `|y|.
have hPow : is_measure_integral mu (partial_norm_power N0 2 (total_scalar_function g)) a%:E.
  apply: (measure_integral_graph_equivalent _ ha2)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  have e : real_power (N0 (g x)) 2 = (g x)^+2.
    by rewrite /N0 ger0_norm // (@real_power_natural_exponent R (g x) 2).
  split.
    move=> hz; exists (g x); by rewrite e.
  move=> [y [hy hz]]; change (g x = y) in hy.
  by move: hz; rewrite -hy e.
have h2 : (1 <= (2:R)) by rewrite ler1n.
have hNorm := @measure_lp_norm_of_integral R X R^o N0 (scalar_absolute_value_norm R) mu
  2 (total_scalar_function g) a%:E hm h2 hg.2.1 hPow.
rewrite /extended_positive_power sobolev_square_root_power // in hNorm.
have hExact := @finite_total_scalar_lp_norm_exact R X mu hm two g hg.
change ((l2 g)%:E = measure_lp_norm mu N0 2 (total_scalar_function g)) in hExact.
rewrite hNorm in hExact.
have he : l2 g = Num.sqrt a := EFin_inj hExact.
by rewrite he sqr_sqrtr.
Qed.

(** The limiting energy in Lemma 6.16 dominates the squared norm
    by integrating the pointwise lower bound of the averaged Hessian. *)
Lemma mk2_6_16_coercive_energy_integral (A : X -> S_m V R^o 2) (D : X -> V) (c a : R) :
  L2 (fun x => N (D x)) ->
  measure_almost_everywhere mu
    [set x | c * (N (D x))^+2 <= elliptic_form_value (A x) (D x) (D x)] ->
  is_measure_integral mu (real_total_integrand (fun x => elliptic_form_value (A x) (D x) (D x))) a%:E ->
  c * (l2 (fun x => N (D x)))^+2 <= a.
Proof.
move=> hD hCoercive hEnergy.
have hL := scalar_l2_square_integral hD (fun x => inner_norm_nonnegative hQ (D x)).
have hL' := @real_total_integral_scale R X mu hm _ _ c hL.
rewrite -lee_fin; apply: (measure_integral_monotone hm hL' hEnergy).
apply: (measure_almost_everywhere_mono hm _ hCoercive)=> x hx.
exists (c * N (D x)^+2)%:E, (elliptic_form_value (A x) (D x) (D x))%:E.
by rewrite !real_total_integrand_graph lee_fin.
Qed.
End EnergyL2Coercivity.
