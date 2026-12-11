(** Giusti (2003), section 10.2, equation (10.21). Iterate the
    normal-gradient bound on a common patch. Each normal step uses
    the tangential children at the previous normal order. *)
From mathcomp Require Import all_boot all_order all_algebra ring
  boolp functions classical_sets cardinality reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric Hom NormDifferentialUP EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  ClassOneWeakHarmonic MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralAlmostEquality SummableRealFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryLocalWeakDerivativeUnique.
From Giusti2003 Require Import BoundaryHomogeneousNormalLayers.
From Giusti2003 Require Import BoundaryHomogeneousNormalEnergyStep.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalEnergyLayers.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation Weak s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation IntSq F a := (Int (fun x => (NH (F x))^+2) a).
Variables (A : S_m H R^o 2) (mass c M : R).
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E)
  (hc : 0 < c) (hM : 0 <= M) (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation w_count := (((n * k + n * m * k)%N)%:R : R).
Local Notation C := (c^-1*(k%:R*(w_count*M))).
Local Notation K := ((2*C^+2+1)*n%:R).
Local Notation Values := (seq 'I_n -> X -> Y).
Local Notation Gradients := (seq 'I_n -> X -> H).
Local Notation layer := (@giusti_10_5_homogeneous_normal_layer R n k U hU A).
Local Notation next_u F := (fun w x => F w x (e ord0)).

Lemma giusti_10_21_normal_gradient_moment_unique (F G G' : X -> H) b :
  (forall i j, Weak ord0 (coord F i j) (coord G i j)) ->
  (forall i j, Weak ord0 (coord F i j) (coord G' i j)) -> IntSq G b -> IntSq G' b.
Proof.
move=> hG hG' hMom.
pose J := [the finType of ('I_m * 'I_k)%type].
have hEq (q : J) := @giusti_10_3_local_weak_derivative_unique R m U hU hUM 1%N
  (gt_one_coordinate_multiindex ord0) (coord F q.1 q.2) (coord G q.1 q.2) (coord G' q.1 q.2) (hG q.1 q.2) (hG' q.1 q.2).
have hAll := @measure_almost_everywhere_countable R T J mu hm setT
  (fun q => [set x : T | G x (e q.1) q.2 = G' x (e q.1) q.2]) (@countableP _ setT) (fun q _ => hEq q).
apply: (@measure_integral_almost_equal R T mu hm _ _ _ hMom).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAll)=> x hx.
exists ((NH (G x))^+2)%:E; rewrite !real_total_integrand_graph; split=> //.
congr (_%:E); rewrite !elliptic_hom_norm_square.
apply: eq_bigr=> i _; apply: eq_bigr=> j _.
by rewrite (hx (i,j) Logic.I).
Qed.

Theorem giusti_10_21_normal_energy_layer_step d (u : Values) (F : Gradients) (energy : nat -> R) :
  layer d.+1 u F ->
  (forall w, (size w <= d.+1)%N -> exists b, IntSq (F w) b /\ b <= energy (size w)) ->
  exists G : Gradients,
    (forall w, (size w <= d)%N -> forall i j, Weak ord0 (coord (F w) i j) (coord (G w) i j)) /\
    layer d (next_u F) G /\
    forall w, (size w <= d)%N -> exists b, IntSq (G w) b /\ b <= K*energy (size w).+1.
Proof.
move=> hLayer hMoment.
have [G [hG hLayerG]] := @giusti_10_5_homogeneous_normal_layer_step R n k U hU hUM A mass c M
  hMass hMassE hc hM hA hStrong d u F hLayer.
exists G; split=> //; split=> // w hw.
have [hField hTang] := hLayer.
have [hEq hF] := hField w (leq_trans hw (leqnSn d)).
have hQ s i j : LP (coord (F (s::w)) i j) /\ Weak (lift ord0 s) (coord (F w) i j) (coord (F (s::w)) i j).
  exact (conj ((hField (s::w) hw).2 i j).1 (@hTang w s hw i j)).
have hMom s : exists b, IntSq (F (s::w)) b /\ b <= energy (size w).+1 := hMoment (s::w) hw.
have [b hB] := choice hMom.
have [G' [g [hG' [_ [hg hBnd]]]]] := @giusti_10_21_homogeneous_normal_energy_step R n k U hU hUM A mass c M
  hMass hMassE hc hM hA hStrong (u w) (F w) (fun s => F (s::w)) b hF hQ (fun s => (hB s).1) hEq.
exists g; split.
- exact: (@giusti_10_21_normal_gradient_moment_unique (F w) G' (G w) g (fun i j => (hG' i j).2.1) (fun i j => hG w hw i j) hg).
have hSum : (\sum_(s < n) b s) <= n%:R*energy (size w).+1.
  have eCount (x : R) : (\sum_(s < n) x) = n%:R*x by rewrite sumr_const card_ord mulr_natl.
  rewrite -eCount.
  by apply: ler_sum=> s _; exact: (hB s).2.
have hTwo : 0 <= (2:R) by rewrite ler0n.
have hC0 : 0 <= 2*C^+2+1 := addr_ge0 (mulr_ge0 hTwo (sqr_ge0 _)) ler01.
apply: le_trans hBnd _.
rewrite -mulrA.
exact: (@ler_wpM2l R _ hC0 _ _ hSum).
Qed.

Theorem giusti_10_21_iterated_normal_gradient_energy d t (u : Values) (F : Gradients) (energy : nat -> R) :
  layer (d+t)%N u F ->
  (forall w, (size w <= d+t)%N -> exists b, IntSq (F w) b /\ b <= energy (size w)) ->
  exists (v : Values) (G : Gradients),
    @giusti_10_5_homogeneous_normal_chain R n k U hU d t u F v G /\ layer d v G /\
    forall w, (size w <= d)%N -> exists b, IntSq (G w) b /\ b <= K^+t * energy (size w+t)%N.
Proof.
elim: t u F energy=> [|t ih] u F energy hLayer hMom.
- rewrite addn0 in hLayer hMom.
  exists u,F; split; first by split.
  by split=> // w; rewrite addn0 expr0 mul1r; exact: hMom.
rewrite addnS in hLayer hMom.
have [G [hG [hLayerG hMomG]]] := @giusti_10_21_normal_energy_layer_step (d+t)%N u F energy hLayer hMom.
have [v [Z [hChain [hLayerZ hMomZ]]]] := @ih (next_u F) G (fun j => K*energy j.+1) hLayerG hMomG.
exists v,Z; split; first by exists G; split.
split=> // w hw.
have [b [hb hBound]] := hMomZ w hw.
exists b; split=> //.
have eBound : K^+t.+1 * energy (size w+t).+1 = K^+t * (K * energy (size w+t).+1).
  by rewrite exprS; ring.
by rewrite addnS eBound; exact: hBound.
Qed.
End BoundaryNormalEnergyLayers.
