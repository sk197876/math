(** MK2, Corollary 3.17, equation (reach:energy).
    Apply the one-dimensional weak-derivative argument to
    the graph momentum g(u)u' on the shortest path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerProductUP InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  EuclideanCoordinateMetric EuclideanCoordinateTopology EuclideanHomOperator HomSpaceTopology
  FiniteCoordinates NormDifferentialUP RealMetricBackground SegmentAverage CurveVariationUP NormedCurveDerivativeUP
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP TotalScalarLpUP.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphMetric
  ReachGraphWeakEquation ReachGraphCoordinateTest ReachMomentumMeasurable ReachMomentumVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphMomentum.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation VM := (real_norm_metric_space (inner_norm_real_norm hV)).
Local Notation E := (inner_metric_space hX).
Local Notation U := (real_line_metric R).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation e := (@coordinate_basis R m).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hmu I).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation Meas f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).

Definition mk2_graph_momentum_rhs (Dg : Hom V B) (v : V) : V :=
  [ffun i=> IP v (Dg (e i) v)/2].

Lemma mk2_graph_momentum_rhs_pairing (Dg : Hom V B) (v w : V) :
  IP w (mk2_graph_momentum_rhs Dg v) = IP v (Dg w v)/2.
Proof.
rewrite -(congr1 Dg (euclidean_coordinate_expansion w)) (linear_sum (hom_as_linear Dg)) /=.
have hEval : (\sum_i Dg (w i*:e i)) v = \sum_i w i*:Dg (e i) v.
  elim/big_rec2: _=> [|i a b _ <-].
  - exact: hom_zeroE.
  - by rewrite hom_addE (linZ (hom_linear Dg)) hom_scaleE.
have hSum (Y: 'I_m->V) : IP v (\sum_i Y i)=\sum_i IP v (Y i).
  elim/big_rec2: _=> [|i a b _ <-].
  - by rewrite (bil0r (inner_bilinear hV)).
  - by rewrite (bilDr (inner_bilinear hV)).
rewrite hEval hSum mulr_suml.
rewrite {1}/euclidean_inner_product.
apply: eq_bigr=> i _.
rewrite /mk2_graph_momentum_rhs ffunE (bilZr (inner_bilinear hV)).
by rewrite /GRing.scale /= mulrA.
Qed.

Theorem mk2_shortest_graph_momentum
    (A : set V) (f : V -> W) (D : V -> Hom V W) (DG : V -> Hom V B)
    (a : V) (r d gamma H L : R) (u : U -> V) (v : U -> VM) :
  let J := [set x : V | NV (x-a)<r] in
  let K : set E := Iota f @` [set x : V | NV (x-a)<=r] in
  let c (t : U) : E := Iota f (u t) in
  let g x := G (D x) in
  0<=d -> d<r -> 0<=gamma -> 0<=H -> 0<=L -> J `<=` A ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, A z -> has_norm_differential NV NB A g z (DG z)) ->
  (forall z, J z -> forall y, NW (D z y)<=gamma*NV y) ->
  (forall z, J z -> NB (g z)<=H) ->
  (forall z, J z -> forall i, NB (DG z (e i))<=L) ->
  (forall x y, J x -> J y -> NB (g x-g y)<=L*NV (x-y)) ->
  (forall i j, continuous (fun t:U=>(g (u t) (e j) i:U))) ->
  (forall i j k, continuous (fun t:U=>(DG (u t) (e i) (e j) k:U))) ->
  (forall t, NV (u t-a)<=d) ->
  (forall s t, NV (u s-u t)<=d*`|s-t|) ->
  mk2_compact_path_family K d c ->
  fine (curve_variation c 0 1)=d ->
  (forall M (z : U -> E), 0<=M -> mk2_compact_path_family K M z ->
    z 0=c 0 -> z 1=c 1 -> d<=fine (curve_variation z 0 1)) ->
  is_measure_measurable_function mu (partial_function_total v) ->
  AE [set t | has_normed_curve_derivative NV u t (v t) /\ NV (v t)<=d] ->
  exists (P : U -> V) C, 0<=C /\
    (forall s t, NV (P s-P t)<=C*`|s-t|) /\
    (forall t : U, P (@segment_clamp R t)= P t) /\
    AE [set t | g (u t) (v t)= P t] /\
    AE [set t | has_normed_curve_derivative NV P t
      (mk2_graph_momentum_rhs (DG (u t)) (v t))].
Proof.
move=> J K c g hd hdr hGamma hH hL hJA hD hG hGrad hG0 hDG0 hG1
  hGC hDGC hU hULip hc hLen hMin hVMeas hv.
pose P t := g (u t) (v t).
pose Rhs t := mk2_graph_momentum_rhs (DG (u t)) (v t).
pose M := H*d+L*d^+2/2.
have hd2 : 0<=d^+2 := exprn_ge0 2 hd.
have hMH : 0<=H*d by rewrite mulr_ge0.
have hML : 0<=L*d^+2/2 by rewrite divr_ge0 ?mulr_ge0 ?ler0n.
have hM : 0<=M by rewrite /M addr_ge0.
have hInside t : J (u t) := le_lt_trans (hU t) hdr.
have hMeas i : Meas (fun t=>v t i).
  exact: mk2_measurable_path_coordinate hVMeas.
have hP i : Meas (fun t=>P t i).
  exact: mk2_graph_momentum_measurable (hGC i) hMeas.
have hRhs i : Meas (fun t=>Rhs t i).
  have hEq : (fun t=>Rhs t i) = (fun t=>IP (v t) (DG (u t) (e i) (v t))/2).
    by apply: funext=> t; rewrite /Rhs /mk2_graph_momentum_rhs ffunE.
  rewrite hEq; apply: mk2_graph_momentum_derivative_measurable hMeas.
  by move=> j k; exact: hDGC i k j.
have hN (T:B) (z:V) := @hom_operator_norm_bound R V V IP IP hV hV m
  (@coordinate_basis R m) (@coordinate_basisP R m) T z.
have hPBound i : AE [set t | `|P t i|<=M].
  apply: (measure_almost_everywhere_mono hn _ hv)=> t [_ hb].
  have h1 := euclidean_coordinate_norm_bound i (P t).
  have h2 := hN (g (u t)) (v t).
  have hB := ler_pM (hom_operator_norm_nonnegative hV hV (@coordinate_basisP R m) (g (u t)))
    (inner_norm_nonnegative hV (v t)) (hG0 _ (hInside t)) hb.
  have h3 : H*d<=M by rewrite /M lerDl.
  exact: le_trans h1 (le_trans h2 (le_trans hB h3)).
have hRhsBound i : AE [set t | `|Rhs t i|<=M].
  apply: (measure_almost_everywhere_mono hn _ hv)=> t [_ hb].
  pose T := DG (u t) (e i).
  change (`|Rhs t i|<=M).
  rewrite /Rhs /mk2_graph_momentum_rhs ffunE -/T normrM normfV (ger0_norm (@ler0n R 2)).
  have hCS := inner_cauchy hV (v t) (T (v t)).
  have hB := ler_pM (hom_operator_norm_nonnegative hV hV (@coordinate_basisP R m) T)
    (inner_norm_nonnegative hV (v t)) (hDG0 _ (hInside t) i) hb.
  have hTv := le_trans (hN T (v t)) hB.
  have h3 := ler_pM (inner_norm_nonnegative hV (v t)) (inner_norm_nonnegative hV (T (v t))) hb hTv.
  have hi : 0<=(2:R)^-1 by rewrite invr_ge0 ler0n.
  apply: le_trans (ler_wpM2r hi (le_trans hCS h3)) _.
  have hSq : d*(L*d)=L*d^+2 by rewrite expr2 mulrCA.
  rewrite /M hSq lerDr.
  exact hMH.
apply: (@mk2_vector_momentum_lipschitz_representative R m P Rhs M hM hP hRhs hPBound hRhsBound).
move=> i phi dPhi C hC hPhiL hPhi0 hPhi1 hPhiCl hPhiM hPhiD.
have he : (fun t=>Rhs t i) = (fun t=>IP (v t) (DG (u t) (e i) (v t))/2).
  by apply: funext=> t; rewrite /Rhs /mk2_graph_momentum_rhs ffunE.
have hEq : (fun t=>P t i*dPhi t+Rhs t i*phi t) =
    (fun t=>g (u t) (v t) i*dPhi t+(IP (v t) (DG (u t) (e i) (v t))/2)*phi t).
  by apply: funext=> t; rewrite -(congr1 (fun F : U->R=>F t) he).
rewrite hEq.
apply: (@mk2_graph_momentum_coordinate_test R m (fun t=>g (u t)) (fun t=>DG (u t)) v i M
  hM (hP i) _ (hPBound i) _ _ phi dPhi C hC hPhiL hPhi0 hPhi1 hPhiCl hPhiM hPhiD).
- by rewrite -he; exact: hRhs i.
- have hHe t := congr1 (fun F : U->R=>F t) he.
  apply: (measure_almost_everywhere_mono hn _ (hRhsBound i))=> t hb.
  by rewrite /= -hHe.
- move=> eta w C0 hC0 hEta0 hEta1 hEta hEtaLip hw hSummable.
  exact: (@mk2_shortest_graph_weak_energy_equation R m q A f D DG a r d gamma C0 H L u v eta w
    hd hdr hC0 hGamma hH hL hJA hD hG hGrad hG0 hG1 hU hULip hc hLen hMin
    hEta0 hEta1 hEta hEtaLip hv hw hSummable).
Qed.
End ReachGraphMomentum.
