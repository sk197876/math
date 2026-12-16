(** MK2, Lemma 6.11. Estimate the Hilbert length of the
    gradient using the component Sobolev norms that define the
    Dirichlet space. The same scalar bound applies to the sum
    of absolute Hessian coordinates in the product-rule estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates RegularityHomColumns
  EuclideanLebesgueHaar EllipticL2 RealMetricBackground MeasureUP MeasurableFunctionUP
  PartialFunctionBasic PartialFunctionPostcomposition MeasurableNormSuperlevels MeasurableGraphEquivalence
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarMeasurability TotalScalarLpNormLaws LinfinitySequenceEnvelope FunctionLatticeSeminormUP.
From Giusti2003 Require Import DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoordinateSum.
Variables (R : realType) (E : choiceType) (J : finType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Lemma mk2_6_11_absolute_coordinate_sum_lp (f : J -> E -> R) :
  (forall j, L (f j)) ->
  L (fun x => \sum_j `|f j x|) /\ N (fun x => \sum_j `|f j x|) <= \sum_j N (f j).
Proof.
move=> hf.
have hP : (1 <= p%:E)%E by rewrite lee_fin.
have hS := @finite_total_scalar_lp_norm_laws R E mu hm p%:E.
have hA j := @total_scalar_lp_absolute R E mu hm p%:E _ (hf j).
have eA j : N (fun x => `|f j x|) <= N (f j).
  apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ (hA j) (hf j))=> x.
  by rewrite normr_id.
have hList (s : seq J) : L (fun x => \sum_(j <- s) `|f j x|) /\
    N (fun x => \sum_(j <- s) `|f j x|) <= \sum_(j <- s) N (f j).
  elim: s=> [|j s [hs hSle]].
  - have e : (fun x : E => \sum_(j <- [::]) `|f j x|) = (fun _ => 0).
      by apply: funext=> x; rewrite big_nil.
    rewrite e big_nil; split; first exact: (@total_scalar_lp_zero R E mu hm p%:E hP).
    by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R E mu hm p%:E hP).
  have e : (fun x => \sum_(l <- j::s) `|f l x|) = (fun x => `|f j x| + \sum_(l <- s) `|f l x|).
    by apply: funext=> x; rewrite big_cons.
  rewrite e big_cons; split; first exact: (@total_scalar_lp_add R E mu hm p%:E _ _ (hA j) hs).
  exact: le_trans (function_seminorm_triangle hS (hA j) hs) (lerD (eA j) hSle).
exact: hList (index_enum J).
Qed.
End DirichletCoordinateSum.

Section DirichletGradientLength.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation e := (@coordinate_basis R m).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Theorem mk2_6_11_hilbert_gradient_norm_from_coordinates (F : X -> H) :
  (forall q : J, L (fun x => F x (e q.1) q.2)) ->
  L (fun x => NH (F x)) /\ N (fun x => NH (F x)) <= \sum_(q : J) N (fun x => F x (e q.1) q.2).
Proof.
move=> hF.
pose c (q : J) x := F x (e q.1) q.2.
pose d x := \sum_(q : J) `|c q x|.
have [hd hB] := @mk2_6_11_absolute_coordinate_sum_lp R E J mu hm p hp c hF.
have hM := @giusti_10_61_euclidean_gradient_measurable R E m k mu hm (F : E -> HT)
  (fun q => (hF q).2.1).
have h := @elliptic_inner_norm_measurable R E mu H dot hH _ hm hM.
have hM0 : is_measure_measurable_function mu (total_scalar_function (fun x => NH (F x))).
  apply: (@real_total_scalar_measurable R E mu hm).
  have hN := @measurable_norm_function R E H NH GH mu hm (partial_function_total (F : E -> HN)) h.
  apply: (measurable_function_graph_equivalent _ hN)=> x z.
  rewrite /partial_function_postcompose /=; split.
  - by move=> [y [hy hz]]; change (F x=y) in hy; rewrite -hy in hz.
  by move=> hz; exists (F x).
have hD x : NH (F x) <= d x.
  apply: le_trans (@regularity_hom_norm_columns R m k (F x)) _.
  have eD : d x=\sum_(i < m) \sum_(j < k) `|c (i,j) x| by rewrite /d pair_bigA.
  rewrite eD.
  apply: ler_sum=> i _.
  rewrite -(@inner_norm_topologyE R Y _ hY (F x (e i) : inner_metric_space hY)).
  exact: euclidean_norm_coordinate_sum.
have hD0 x : 0 <= d x by rewrite /d sumr_ge0 // => i _; exact: normr_ge0.
have hErr x : `|NH (F x)| <= `|d x|.
  by rewrite (ger0_norm (inner_norm_nonnegative hH _)) (ger0_norm (hD0 x)); exact: hD.
have hL := @total_scalar_lp_domination R E mu hm p%:E d _ hd hM0 hErr.
split=> //.
exact: le_trans (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hL hd hErr) hB.
Qed.
End DirichletGradientLength.
