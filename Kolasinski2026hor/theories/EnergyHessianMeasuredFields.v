(** MK2, Lemma 6.16, pp. 21–22.
    The actual averaged Hessian pairs measurable linear-map fields
    in the weak identity and the final energy estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates EuclideanRankOneInner
  HomSpaceNormTopology InnerSpaceCountableBase InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity
  MetricProductBackground RealMetricBackground
  MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalBasic
  CountableBaseMeasurablePair PartialFunctionUP PartialFunctionBasic
  BorelFunctionUP BorelFunctionBasic EllipticSystemForms SymmetricForms EllipticCoordinateEnergy
  EllipticFrozenProductMeasurable TotalScalarLpUP TotalScalarMeasurability
  FunctionLatticeLaws DaniellSpaceEmbedding ScalarCountableEmbedding SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeasuredFields.
Variables (R : realType) (m k : nat).
Local Notation U := (R_n R m).
Local Notation V := (R_n R k).
Local Notation H := (Hom U V).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation W := (inner_metric_space hH).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product W W).
Local Notation T := (real_line_metric R).
Local Notation B := (S_m H R^o 2).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation e := (fun i : I => euclidean_rank_one_hom (@coordinate_basis R m i.1) (@coordinate_basis R k i.2)).
Local Notation coeff L i := (L (@coordinate_basis R m i.1) i.2).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Meas f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).

Lemma mk2_6_16_measurable_hom_pair (F G : X -> W) :
  Meas F -> Meas G -> Meas (fun x => ((F x,G x) : P)).
Proof.
move=> hF hG.
have [r [b hb]] := @hom_space_finite_basis R U V m (@coordinate_basis R m) (@coordinate_basisP R m)
  k (@coordinate_basis R k) (@coordinate_basisP R k).
have [C hC] := @inner_space_countable_open_base R H Q hH r b hb.
have hPair := @countable_base_measurable_pair R X W W mu
  (partial_function_total F) (partial_function_total G) C C hm hC hC hF hG.
apply: (measurable_function_graph_equivalent _ hPair)=> x -[u v].
change (F x=u /\ G x=v <-> (F x,G x)=(u,v)); split.
- by move=> [<- <-].
by move=> [<- <-].
Qed.

Lemma mk2_6_16_measurable_hom_subtract (F G : X -> W) :
  Meas F -> Meas G -> Meas (fun x => (F x-G x : W)).
Proof.
move=> hF hG.
have hPair := mk2_6_16_measurable_hom_pair hF hG.
pose sub (p : P) := (p.1-p.2 : W).
have hSub : continuous sub.
  apply: (@metric_fixed_lipschitz_continuous R P W sub 2 (ler0n R 2))=> x y.
  rewrite metric_product_distanceE.
  change (inner_norm hH ((x.1-x.2)-(y.1-y.2)) <=
    2*Order.max (inner_norm hH (x.1-y.1)) (inner_norm hH (x.2-y.2))).
  have eSub : (x.1-x.2)-(y.1-y.2) = (x.1-y.1)-(x.2-y.2).
    by rewrite !opprB [y.2-y.1]addrC [y.2-x.2]addrC addrACA.
  rewrite eSub.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  have hTwo : (2:R) = 1+1 by [].
  rewrite inner_normN hTwo mulrDl !mul1r.
  apply: lerD; by rewrite le_max lexx ?orbT.
exact: (@measurable_total_borel_postcomposition R X P W mu hm _ sub hPair (continuous_borel_function hSub)).
Qed.

Theorem mk2_6_16_measurable_averaged_hessian_pairing
    (A : P -> B) (s v F G : X -> W) :
  (forall u w, is_borel_function (fun p : P => (elliptic_form_value (A p) u w : T))) ->
  Meas s -> Meas v -> Meas F -> Meas G ->
  is_measure_measurable_function mu (real_total_integrand
    (fun x => elliptic_form_value (A (s x,v x)) (F x) (G x))).
Proof.
move=> hA hs hv hF hG.
pose par x := ((s x,v x) : P).
have hP : Meas par := mk2_6_16_measurable_hom_pair hs hv.
have hMat u w : M (fun x => elliptic_form_value (A (par x)) u w).
  apply: (@real_total_scalar_measurable R X mu hm).
  exact: (@measurable_total_borel_postcomposition R X P T mu hm par _ hP (hA u w)).
have hEntry (J : X -> W) (i : I) : Meas J -> M (fun x => coeff (J x) i).
  move=> hJ; apply: (@real_total_scalar_measurable R X mu hm).
  exact: (@measurable_total_borel_postcomposition R X W T mu hm J _ hJ
    (continuous_borel_function (@elliptic_hom_entry_continuous R m k i.1 i.2))).
have hProd (f g : X -> R) : M f -> M g -> M (fun x => f x*g x).
  move=> hf hg.
  have hMul : continuous (fun z : T * T => (z.1*z.2 : T)).
    change (continuous (fun z : R^o * R^o => z.1*z.2)).
    move=> z; apply: cvgM; [exact: cvg_fst|exact: cvg_snd].
  exact (@total_scalar_continuous_binary_operation R X mu hm f g (fun z : T * T => (z.1*z.2 : T)) hMul hf hg).
have hSum (J : finType) (f : J -> X -> R) : (forall j, M (f j)) -> M (fun x => \sum_j f j x).
  move=> hf.
  have -> : (fun x => \sum_j f j x) = (fun x => \sum_(j <- enum J) f j x).
    by apply: funext=> x; rewrite big_enum.
  have hLat := @total_scalar_measurable_lattice R X mu hm.
  apply: (@lattice_finite_sum_member R X _ hLat J (enum J) f _ (fun j _ => hf j)).
  exact: (@measurable_total_constant R X (real_norm_metric_space (scalar_absolute_value_norm R)) mu hm 0).
have eMat : (fun x => elliptic_form_value (A (par x)) (F x) (G x)) =
     fun x => \sum_(i : I) \sum_(j : I) coeff (F x) i * coeff (G x) j *
       elliptic_form_value (A (par x)) (e i) (e j).
  by apply: funext=> x; exact: elliptic_coordinate_energy.
change (is_measure_measurable_function mu (real_total_integrand
  (fun x => elliptic_form_value (A (par x)) (F x) (G x)))).
rewrite eMat.
apply: (@scalar_real_integrand_measurable R X mu hm).
apply: (hSum I _) => i.
apply: (hSum I _) => j.
exact: (@hProd _ _ (@hProd _ _ (hEntry F i hF) (hEntry G j hG)) (hMat (e i) (e j))).
Qed.
End MeasuredFields.
