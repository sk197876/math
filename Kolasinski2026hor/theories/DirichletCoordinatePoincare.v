(** MK2, Lemma 6.11, p. 18, (4). Apply the zero-trace
    Poincare inequality of Gilbarg–Trudinger §7.8 to the
    prescribed representatives of the first weak derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  EuclideanLebesgueHaar EuclideanBallVolume InnerNormTopologyAdapters BorelRegularMeasureUP
  BorelRegularRestriction TopologicalBorel MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality SymmetricMultiIndices RealPower.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevDerivativeUniqueness
  SobolevTraceGradientApproximation SobolevGradientLength SobolevZeroTracePoincare.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoordinatePoincare.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hB : borel_set U).
Variables p mass : R.
Hypotheses (hmDim : (0 < m)%N) (hp : 1 < p) (hMass : 0 < mass) (hVol : Leb U=mass%:E).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation rho := (real_power (mass/(euclidean_unit_ball_volume R m)) (m%:R)^-1).
Local Notation grad w := (fun x : X => [ffun i => w i x]).

Theorem mk2_6_11_coordinate_poincare (u : X -> R) (w : 'I_m -> X -> R) :
  @in_zero_trace_sobolev_space R m U hU 1%N p u ->
  (forall i, L (w i) /\ Weak i u (w i)) ->
  N u <= rho*N (fun x => NX (grad w x)).
Proof.
move=> hu hw.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R m) hB.
have hFin : mu setT=mass%:E by rewrite /measure_restrict setIT.
have [D [hD hBound]] := @gt_7_44_sobolev_zero_trace_poincare R m hmDim U hU hB mass p hMass hp hVol u hu.
have hE i : measure_almost_everywhere mu [set x : E | (D ord_max (gt_one_coordinate_multiindex i)) x=w i x].
  have [hW hL] := hD.2 ord_max (gt_one_coordinate_multiindex i).
  exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N U hU hUM p mass
    (gt_one_coordinate_multiindex i) u _ _ hp (ltW hMass) hFin hW (hw i).2 hL (hw i).1).
have hAE := @measure_almost_everywhere_countable R E 'I_m mu hm setT
  (fun i => [set x : E | (D ord_max (gt_one_coordinate_multiindex i)) x=w i x])
  (finite_set_countable (@finite_finset [the finType of 'I_m] setT)) (fun i _ => hE i).
have hEq : measure_almost_everywhere mu [set x : E | NX (gt_first_order_gradient D x)=NX (grad w x)].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  congr (NX _); apply/ffunP=> i.
  by rewrite /gt_first_order_gradient !ffunE; exact: hx i Logic.I.
have hD1 := @gt_first_order_gradient_length_lp R m U p (ltW hp) D (fun i a => (hD.2 i a).2).
have hG : L (fun x => NX (grad w x)).
  apply: (@gt_sobolev_gradient_length_lp R E m mu hm p (ltW hp))=> i.
  suff e : (fun x : X => grad w x i)=w i by rewrite e; exact: (hw i).1.
  by apply: funext=> x; rewrite ffunE.
rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm hD1 hG hEq) in hBound.
exact: hBound.
Qed.
End DirichletCoordinatePoincare.
