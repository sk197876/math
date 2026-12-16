(** MK2, Lemma 6.11, p. 18. A vanishing gradient in the
    zero-trace domain forces the value and weak Hessian to
    vanish as Sobolev classes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume RealPower InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates Hom
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  SubsetIntegralAlmostZero MeasureSubsetIntegral SummableRealFunctionUP
  BorelRegularMeasureUP TopologicalBorel TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpAlmostEquality
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP SymmetricMultiIndices SubspaceCarrier.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevDerivativeUniqueness SobolevTraceGradientApproximation
  SobolevGradientLength.
From GT2001 Require Import SobolevLinearFamilies.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletCoordinatePoincare.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVanishingJets.
Variables (R : realType) (m k : nat).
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
Local Notation HM0 := (ltW hMass).
Hypothesis hFin : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation e := (@coordinate_basis R m).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp HM0 hFin).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R _ S).
Local Notation u := (@mk2_6_11_sobolev_value R m k).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation H := (@mk2_6_11_sobolev_hessian R m k).
Local Notation norm := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp HM0 hFin).

Lemma mk2_6_11_weak_derivative_of_null_representative (f w : X -> R) i :
  L f -> L w -> Weak i f w -> measure_almost_everywhere mu [set x | f x=0] ->
  measure_almost_everywhere mu [set x | w x=0].
Proof.
move=> hf hw hW hF.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R m) hB.
have h0 : L (fun _ => 0) := @total_scalar_lp_zero R E mu hm p%:E ltac:(by rewrite lee_fin ltW).
have [hz _ _] := @gt_7_5_weak_derivative_zero R m U hU p mass hp HM0 hFin 1%N (gt_one_coordinate_multiindex i).
have hAEon := (@restricted_almost_everywhere_iff R E Leb U _).1 hF.
have hNull : Weak i f (fun _ => 0).
  have [hLoc _ _] := hW.
  split=> // theta.
  exists 0; split; last first.
    rewrite mulr0; apply: (@subset_integral_almost_zero R E Leb hLeb U _).
    apply: (@measure_almost_everywhere_on_implication R E Leb U _).2.
    apply: (@measure_almost_everywhere_mono R E Leb hLeb setT _ _ (measure_almost_everywhere_true hLeb))=> x _ hx.
    apply/real_total_integrand_graph.
    by rewrite mul0r.
  apply: (@subset_integral_almost_zero R E Leb hLeb U _).
  apply: (@measure_almost_everywhere_on_implication R E Leb U _).2.
  apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hAEon)=> x hx hxU.
  apply/real_total_integrand_graph.
  by rewrite (hx hxU) mul0r.
exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N U hU hUM p mass
  (gt_one_coordinate_multiindex i) f w _ hp HM0 hFin hW hNull hw h0).
Qed.

Theorem mk2_6_11_zero_gradient_sobolev_norm (v : W) :
  measure_almost_everywhere mu [set x : E | G (value v) x=0] -> norm v=0.
Proof.
move=> hAE.
have [hV [hF hW]] := @mk2_6_11_sobolev_jet_properties R m k U hU p (value v) (subspace_valP v).
have hZero f : L f -> measure_almost_everywhere mu [set x | f x=0] -> N f=0.
  move=> hf hh.
  by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_almost_zero_norm R E mu hm p%:E f hf hh).
have hG i j : measure_almost_everywhere mu [set x : E | G (value v) x (e i) j=0].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  by change (G (value v) x (e i) j=0); rewrite hx hom_zeroE ffunE.
have hNV j : N (fun x => u (value v) x j)=0.
  have h := @mk2_6_11_coordinate_poincare R m U hU hB p mass hmDim hp hMass hVol
    (fun x => u (value v) x j) (fun i x => G (value v) x (e i) j) (hV j).2 (fun i => hF i j).
  pose P x := [ffun i => G (value v) x (e i) j].
  have hP : L (fun x => NX (P x)).
    apply: (@gt_sobolev_gradient_length_lp R E m mu hm p (ltW hp))=> i.
    have e0 : (fun x => P x i) = (fun x => G (value v) x (e i) j) by apply: funext=> x; rewrite /P ffunE.
    by rewrite e0; exact: (hF i j).1.
  have hP0 : measure_almost_everywhere mu [set x : E | NX (P x)=0].
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
    have e0 : P x =0 by apply/ffunP=> i; rewrite /P !ffunE hx hom_zeroE ffunE.
    by change (NX (P x)=0); rewrite e0 inner_norm0.
  have hN0 := hZero _ hP hP0.
  have hN0' : N (fun x => NX ([ffun i => G (value v) x (e i) j] : X))=0 := hN0.
  rewrite hN0' mulr0 in h.
  apply/eqP; rewrite eq_le; apply/andP; split; first exact: h.
  exact: (@function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ (hV j).1).
rewrite /norm /mk2_6_11_sobolev_representative_norm.
apply: big1=> q _.
case: q=> [j|[[i j]|[[i l] j]]] /=.
- have e0 : (fun x => u (value v) x j)=value v (inl j) by apply: funext=> x; rewrite /u ffunE.
  by rewrite -e0; exact: hNV.
- have e0 : (fun x => G (value v) x (e i) j)=value v (inr (inl (i,j))).
    by apply: funext=> x; rewrite mk2_6_11_sobolev_gradient_entry.
  rewrite -e0; exact: (hZero _ (hF i j).1 (hG i j)).
apply: hZero (hW i l j).1 _.
exact: (@mk2_6_11_weak_derivative_of_null_representative _ _ i (hF l j).1 (hW i l j).1 (hW i l j).2 (hG l j)).
Qed.
End DirichletVanishingJets.
