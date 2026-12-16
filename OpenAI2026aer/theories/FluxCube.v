(** OpenAI (2026), Lemma 6.2. The part of the tilt left on the cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy FluxIntegral FluxLower FluxCutMass
  FluxExcluded FluxCap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxCube.
Variable R : realType.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

Local Notation pow := (@real_power R).

(** Source for [aer_flux_cube]: blueprint eq:pk:flux-lower,
    eq:pk:bad-flux and eq:pk:reverse-fraction. The number X0
    is the volume of the cube. We integrate T over the whole
    domain. On the complement of the cube it controls C. *)
Theorem aer_flux_cube (L z p X0 J g : R) (j k : nat)
    (G V q P T W A F C : X -> R) (u f v m w t : R) :
    16 <= L -> 2 < p -> 0 < z -> 0 < X0 -> (k+10)%:R <= (p-2)* j%:R ->
    J <= L^+2* z^+2* X0 ->
    u <= L^+2* z^+2 -> z^+2/L <= f -> v <= L* z^+2 ->
    m <= (L^+(j+j+10))^-1 -> w <= L^+k* pow z p -> t <= z^+2/L^+8 ->
    int A u -> int F f -> int C v -> int q m -> int P w -> int T t -> int W g ->
    ae [set x | [ /\ 0 <= A x, 0 <= C x, (F x)^+2 <= A x* C x,
      0 <= q x /\ 0 <= P x /\ 0 <= T x /\ 0 <= W x &
      [ /\ 0 <= G x, 0 <= V x, G x <= q x, G x* pow (V x) p <= P x &
        A x <= G x*(V x)^+2 ] \/ C x <= T x \/ C x <= (L^+3/X0)* W x ]] ->
    z^+2/L^+8 <= g/X0 /\ (L^+10)^-1* J <= g.
Proof.
move=> size p2 zp xp rate cap ub low vb small moment tail ia iF ic iq iw it ig pt.
have l1 := le_trans (ler1n R 16) size.
have lp := lt_le_trans ltr01 l1.
pose h := L^+j* z.
pose b := L^+3/X0.
have hp : 0 < h := mulr_gt0 (exprn_gt0 j lp) zp.
have bp : 0 < b := divr_gt0 (exprn_gt0 3 lp) xp.
have pn i := mulr_gt0 (ltr0n R 2) (exprn_gt0 i lp).
have icut := real_total_integral_add mm (real_total_integral_scale mm (h^+2) iq)
  (real_total_integral_scale mm (pow h (p-2))^-1 iw).
have iout := real_total_integral_add mm it (real_total_integral_scale mm b ig).
have high : h^+2* m+(pow h (p-2))^-1* w <= z^+2/L^+8.
  have lo := aer_flux_cut_mass z lp small.
  have hi := aer_flux_cut_tail l1 zp rate moment.
  have l2 : 2 <= L by lra.
  exact (le_trans (lerD lo hi) (aer_flux_cut_add l2 (sqr_ge0 z))).
have outer : t+b* g <= z^+2/L^+8+L^+3*(g/X0).
  by rewrite /b mulrAC -mulrA; exact (lerD tail (lexx _)).
suff main : z^+2/L^+8 <= g/X0.
  exact (conj main (aer_flux_fraction size xp cap main)).
apply: (aer_flux_lower size (exprn_gt0 2 zp) low ub vb high outer).
apply: (aer_flux_on_two_regions mm (pn 2%N) (pn 3%N) ia iF ic icut iout).
apply: (measure_almost_everywhere_mono mm _ pt)=> x [an cn sq [qn [vn [tn wn]]] region].
exact (aer_flux_cap p2 hp (ltW bp) an cn sq qn vn tn wn region).
Qed.
End FluxCube.
