(** MK2, Corollary 4.8. Integrate the pointwise estimate, use
    Hölder on the mixed height-tilt term, and absorb the quadratic term. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic PartialExtendedOrderLoci TotalScalarLpUP TotalScalarLpNormLaws
  TotalLpPairingBound TotalScalarLpFiniteSeminorm FiniteLpLowerLimitFiniteness
  LpConjugatePair ConjugateExponents RealPower RealPowerContinuity.
From MK2 Require Import HeightTiltAbsorption.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTiltIntegrated.
Variables (R : realType) (X : choiceType) (V : set X -> \bar R).
Hypothesis hV : is_measure V.
Local Notation two := ((2:R)%:E).
Local Notation L2 f := (total_scalar_lp V two f).
Local Notation l2 f := (finite_total_scalar_lp_norm V two f).
Local Notation I f a := (is_measure_integral V (real_total_integrand f) a%:E).

Lemma mk2_height_tilt_integrate (f g W : X -> R) (n m : nat) (A k : R) :
  (m<=n)%N -> 0<=A -> 0<=k ->
  L2 f -> L2 g -> (forall x, 0<=f x) -> (forall x, 0<=g x) -> I W 0 ->
  (forall x, f x^+2<=W x+(2*A+n%:R*k)*(f x*g x)+(2 * m%:R*k^+2)*g x^+2) ->
  l2 f <= 2*(2*A+n%:R*k) * (l2 g).
Proof.
move=> hmn hA hk hf hg hf0 hg0 hW hPt.
have hNorm0 (u : X -> R) (hu : L2 u) : 0<=l2 u.
  apply: fine_ge0.
  exact: (@total_scalar_lp_norm_nonnegative R X V hV _ _ hu.1 hu.2.1).
have hU2 (u : X -> R) (hu : L2 u) (hu0 : forall x, 0<=u x) :
    I (fun x=>u x^+2) ((l2 u)^+2).
  have he := @nonnegative_total_lp_power_integral R X V hV 2 u hu hu0.
  rewrite (real_power_two (hNorm0 u hu)) in he.
  apply: (measure_integral_graph_equivalent _ he)=> x z.
  rewrite real_total_integrand_graph.
  change ((real_power (u x) 2)%:E = z <-> ((u x)^+2)%:E = z).
  by rewrite real_power_two.
have hPair : is_lp_conjugate_pair two two.
  left; exists (2:R).
  have e : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent e divr1 ltr1n.
have [b [hb hB]] := @total_lp_pairing_integral_bound R X V hV two two f g hPair hf hg.
pose c := 2*A+n%:R*k.
pose d := 2 * m%:R*k^+2.
have hc : 0<=c by rewrite /c addr_ge0 ?mulr_ge0 ?ler0n.
have hTerm := real_total_integral_add hV hW (real_total_integral_scale hV c hb).
have hR := real_total_integral_add hV hTerm (real_total_integral_scale hV d (hU2 g hg hg0)).
rewrite add0r in hR.
have hDom : measure_almost_everywhere V (partial_extended_le_locus
    (real_total_integrand (fun x=>f x^+2))
    (real_total_integrand (fun x=>W x+c*(f x*g x)+d*g x^+2))).
  apply: (@measure_almost_everywhere_mono R X V hV setT _ _ (measure_almost_everywhere_true hV))=> x _.
  exists (f x^+2)%:E, (W x+c*(f x*g x)+d*g x^+2)%:E.
  do 2 (split; first exact/real_total_integrand_graph).
  by rewrite lee_fin.
have hL := @measure_integral_monotone R X V hV _ _ _ _ (hU2 f hf hf0) hR hDom.
rewrite lee_fin in hL.
have hBound := ler_wpM2l hc (le_trans (ler_norm b) hB).
have hF := hNorm0 f hf.
have hG := hNorm0 g hg.
have hSf : Num.sqrt ((l2 f)^+2)=l2 f by rewrite sqrtr_sqr ger0_norm.
have hSg : Num.sqrt ((l2 g)^+2)=l2 g by rewrite sqrtr_sqr ger0_norm.
have h1 : (l2 f)^+2<=c * (l2 f) * (l2 g)+d*(l2 g)^+2 by nra.
have h2 := @mk2_height_tilt_absorption R m n A k ((l2 g)^+2) ((l2 f)^+2)
  hmn hA hk (sqr_ge0 _) (sqr_ge0 _).
rewrite hSf hSg in h2.
exact: h2 h1.
Qed.
End HeightTiltIntegrated.
