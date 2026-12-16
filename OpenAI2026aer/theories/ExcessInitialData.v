(** OpenAI (2026), Section 5.4. The cost at and immediately before the threshold. *)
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
  ConfigurationSupport ExcessWells ExcessInitialControl ExcessInitialSize ExcessInitialBall ExcessInitialMoment ExcessAdjusted.
From Federer Require Import InnerNormInequalities RealPowerSuccessor RealPowerContinuity
  RealPowerNaturalHausdorff RealPowerDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInitialData.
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
Local Notation M0 := (fun x => M (scale (g x))).
Local Notation dist := (@aer_list_distance R j q qp u).
Local Notation f := (fun x => dist (g x)).


Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (k : nat) (P F I L t p C C1 B R0 : R).
Local Notation a := (F^+2).
Local Notation N0 := (3* m+30)%N.
Local Notation K := (P^+N0).
Local Notation r := (l*(2*a*t)).
Local Notation D := ((l*t)^+m).
Local Notation J := (t^+2*E (-a)).
Local Notation d := (E (-@aer_excess_adjusted R a)).
Local Notation root := (Num.sqrt J).
Local Notation tol := (q%:R*(10*(32*(a^+9*R0)*root))+8*C1*a^+9*root).

(** Source for [aer_excess_initial_data]: blueprint ex:initialization.
    The same higher moment controls both the initial
    estimate and the preceding radial comparison. *)
Theorem aer_excess_initial_data (b h y v w Y : R) :
    0 < l -> 0 < s -> 0 < t -> uniq W ->
    1 <= F -> F <= P -> 8 <= P -> 0 <= I -> J <= L*I -> L <= P ->
    (N0*7+2 <= k)%N -> 2 < p <= 3 ->
    0 <= C1 -> 0 <= R0 <= P^+6 -> 320*q%:R+8*C1 <= P -> 2*C <= P ->
    d <= 1 -> 1+q%:R*B <= P -> Y <= B*r^+m ->
    0 <= v <= d*(r/2)^+m+q%:R*Y ->
    measure_measurable mu A -> mu A = v%:E ->
    0 <= w -> pow ((r^+m)^-1*w) p^-1 <= C*r*Num.sqrt d ->
    is_measure_integral (measure_restrict mu A)
      (real_total_integrand (fun x => pow (f x) p)) w%:E ->
    (forall i, exists v, v \in W /\ mdist (scale (u i)) v <= tol) ->
    int G b -> int H h -> int (fun x => G x*M0 x) y ->
    b <= P -> h <= P*J ->
    (forall x, 0 <= G x <= P/D) -> (forall x, 0 <= H x) ->
    (forall x, ~ A x -> G x*M0 x <= H x) ->
    y <= P^+k*I.
Proof.
move=> lp sp tp uq fp cap large inn ji le enough range0 cn fit fee point d1 price
  vol /andP[vn cost] ma value wn moment ip covered ig ih iu main tail gn hn outside.
have jp := mulr_gt0 (exprn_gt0 2 tp) (real_exponential_positive laws (-a)).
have rp : 0 < root by rewrite sqrtr_gt0.
have [big pk _ _ _] := @aer_excess_initial_size R m P F fp cap large.
have [pos dp scaled volume] := @aer_excess_initial_ball R m P F fp cap large
  l t lp tp d1 q%:R B Y v (ler0n R q) price vol cost.
have [nn small entry] := @aer_excess_initial_entry R m P F fp cap large q%:R C C1
  R0 root (ler0n R q) cn fit fee point (ltW rp).
have tight : l^-1*(C*r*Num.sqrt d) <= K*root.
  by rewrite (@aer_excess_initial_root R F fp l t lp tp C).
have pn := le_trans (ler0n R 8) large.
have pay : P/D <= K/D by apply: ler_wpM2r=> //; rewrite invr_ge0 (ltW dp).
have bound := @aer_excess_initial_moment R X mu mm j m q qp A G H u g l s W
  K p tol root r C d (P/D) v w D b h y lp sp uq big range0 rp dp
  (divr_ge0 pn (ltW dp)) pay nn small vn volume pos scaled tight ma value wn moment
  ip covered ig ih iu gn hn outside.
rewrite sqr_sqrtr ?(ltW jp) // in bound.
exact (@aer_excess_initial_total R m k P F fp cap large b h L J I y enough main tail
  inn (ltW jp) ji le bound).
Qed.
End ExcessInitialData.
