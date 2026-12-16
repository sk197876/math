(** OpenAI (2026), Section 5.4. The moment of the initial wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MeasureRestriction.
From OpenAI2026aer Require Import IntegralCauchy FluxMultiplier FluxMomentTerm FluxMomentPrice
  NormalList.

From OpenAI2026aer Require Import RealIntegrals FluxExponent FluxMoment FluxMomentRoot
  ConfigurationSupport ExcessWells ExcessInitialControl.
From Federer Require Import InnerNormInequalities RealPowerSuccessor RealPowerContinuity
  RealPowerNaturalHausdorff RealPowerDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInitialMoment.
Variable R : realType.
Local Notation pow := (@real_power R).
Variables (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (j m q : nat) (qp : (0 < q)%N).
Local Notation V := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation Z := (inner_metric_space hZ).
Local Notation N := (inner_norm hZ).
Variables (A : set X) (G H : X -> R) (u : 'I_q -> V) (g : X -> V)
  (l s : R) (W : seq V).
Local Notation M := (@aer_excess_moment R j s W).
Local Notation scale := (fun z : V => (l^-1 *: z : Z)).
Local Notation J := (fun x => M (scale (g x))).
Local Notation dist := (@aer_list_distance R j q qp u).
Local Notation f := (fun x => dist (g x)).

(** Source for [aer_excess_initial_moment]: blueprint
    ex:initialization and eq:ex:rough-height. On the patch
    the distance to the initial wells is bounded above
    by a Lipschitz function of the normal coordinates.
    Use the higher moment from Lemma 2.7 for that majorant. *)
Theorem aer_excess_initial_moment (B p a z r C d c v w D b h y : R) :
    0 < l -> 0 < s -> uniq W ->
    8 <= B -> 2 < p <= 3 -> 0 < z -> 0 < D -> 0 <= c -> c <= B/D ->
    0 <= a -> a <= B*z -> 0 <= v -> v <= B*D ->
    0 < r -> r^+m <= B*D -> l^-1*(C*r*Num.sqrt d) <= B*z ->
    measure_measurable mu A -> mu A = v%:E ->
    0 <= w -> pow ((r^+m)^-1*w) p^-1 <= C*r*Num.sqrt d ->
    is_measure_integral (measure_restrict mu A)
      (real_total_integrand (fun x => pow (f x) p)) w%:E ->
    (forall i, exists v, v \in W /\ mdist (scale (u i)) v <= a) ->
    int G b -> int H h -> int (fun x => G x*J x) y ->
    (forall x, 0 <= G x <= c) -> (forall x, 0 <= H x) ->
    (forall x, ~ A x -> G x*J x <= H x) ->
    y <= (b+B^+7)*z^+2+h.
Proof.
move=> lp sp uq size0 /andP[pp top] zp dp cn price an entry vn volume rp vol
  cap ma value wn root ip covered ig ih iu gn hn outside.
have p0 := lt_trans (ltr0n R 2) pp.
have [rn moment] := @aer_flux_moment_root R w p r C d m wn p0 rp root.
have ln : 0 <= l^-1 by rewrite invr_ge0 (ltW lp).
pose K (z : V) := a+l^-1*dist z.
have lip x y0 : K x <= K y0+l^-1*N (x-y0).
  rewrite /K -addrA lerD2l -mulrDr.
  exact (ler_wpM2l ln (aer_list_triangle qp u x y0)).
have fee i : K (u i) <= a.
  have [j0 [_ low]] := aer_list_nearest qp u (u i).
  have le := low i; rewrite subrr inner_norm0 in le.
  by apply: (le_trans (lerD (lexx a) (ler_wpM2l ln le))); rewrite mulr0 addr0.
have [P [t [iP bound pn pay]]] := @aer_flux_moment R X mu mm j q qp A g u K
  B p a z l^-1 (C*r*Num.sqrt d) c v w D (r^+m) size0 (introT andP (conj p0 top))
  (ltW zp) dp cn price an entry vn volume ln rn cap moment (ltW (exprn_gt0 m rp)) vol
  ma value ip lip fee.
apply: (@aer_excess_initial_control R X mu mm A G H P (fun x => K (g x))
  J z p (B^+7) b h t y zp pp ig ih iP iu (fun x => (andP (gn x)).1)
  hn pn _ outside bound).
move=> x ax.
have [i [eqn _]] := aer_list_nearest qp u (g x).
have [v0 [wv close]] := covered i.
have nn : 0 <= K (g x).
  by rewrite /K eqn; exact (addr_ge0 an (mulr_ge0 ln (inner_norm_nonnegative hZ _))).
split=> //; last exact (pay _ ax nn _ (gn _)).
have le := (@aer_excess_well_upper R j s sp W (scale (g x)) uq).2 v0 wv.
apply: (le_trans le).
apply: (lerXn2r 2 (inner_norm_nonnegative hZ _) nn).
rewrite -inner_metric_distanceE /K eqn addrC.
apply: (le_trans (metric_triangle _ (scale (u i)) _)).
apply: (lerD _ close).
by rewrite inner_metric_distanceE -scalerBr inner_normZ normfV (gtr0_norm lp).
Qed.
End ExcessInitialMoment.
