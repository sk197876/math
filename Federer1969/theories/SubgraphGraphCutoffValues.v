(** Federer (1969), 4.5.9, pp. 487–489. A single cutoff from 4.5.8
    equals one on the part of a Lipschitz graph above the compact
    support of a base test, and its derivative is zero there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormClassZeroWhole
  NormCompactFunctionBound InnerNorm GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness LipschitzUP
  MetricLocalLipschitzContinuity IsotropyGroupTopology CurrentDomain
  CurrentSpaces CurrentTestExteriorDerivative CurrentZeroCovectorMaps
  AlternatingForms AlternatingZero NormalTopSlab NormalTopSlabForm
  NormalTopCoefficient
  NormalTopIntegrable NormalTopPullbackField NormalTopCutoff
  NormalTopCutoffBound NormalTopCutoffTests NormalTopCutoffLifts
  SubgraphGraphMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphGraphCutoffValues.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation DZ k := (@current_test_space R h2 n setT hV k).
Local Notation DX k := (@current_test_space R h2 (n + 1) setT hU k).
Local Notation tv k := (@current_test_value R h2 (n + 1) setT hU k).
Local Notation point := (@normal_top_point R n).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation spt k := (@normal_top_pullback_support R h2 n k).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation field := (@normal_top_pullback_field R h2 n d).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation g := (subgraph_graph_map f).
Local Notation lift x := (exist _ (g x) (mem_set Logic.I) : UT).

(** Source for [subgraph_graph_cutoffs_on_test]: when applying the
    identities of 4.5.8 to a locally Lipschitz graph in the discussion
    of Federer 4.5.9, pp. 487–489, one cutoff suffices over a fixed
    base test since the height is bounded on its support. Supporting
    lemma including the differentiated test. *)
Lemma subgraph_graph_cutoffs_on_test (psi : DZ d) :
  exists j, forall x,
    [ /\ tv d (@normal_top_theta R h2 d psi j) (g x) = field psi (lift x),
      tv d (@normal_top_omega R h2 d psi j) (g x) = 0 &
      zero_form_value (tv 0 (@normal_top_lower_test R h2 d psi j) (g x)) =
        coef (dtest psi) x].
Proof.
pose K := (set_val : current_domain R n setT -> EZ) @`
  (spt d psi `|` spt n (dtest psi)).
have hK : compact K.
  apply: continuous_compact (continuous_subspaceT
    (@set_type_val_continuous EZ setT)) _.
  exact: compactU (@normal_top_pullback_support_compact R h2 n d psi)
    (@normal_top_pullback_support_compact R h2 n n (dtest psi)).
have hc := norm_continuous_whole_class_zero
  (metric_local_lipschitz_continuous_whole hLip).
have [r [hr hBound]] := @norm_class_zero_compact_bounded R Z R^o NZ NA
  hNZ hNA setT K f hK (subsetT K) hc.
pose j := Num.bound r.
have hRadius : r < j.+1%:R.
  apply: lt_le_trans (archi_boundP (ltW hr)) _.
  by rewrite ler_nat.
exists j => x.
pose y := lift x.
have hHeight : Y (set_val y) = f x := subgraph_graph_height f x.
have hSmall : K x -> `|f x| < j.+1%:R.
  by move=> hx; exact: le_lt_trans (hBound x hx) hRadius.
have hb : K x -> normal_top_slab_cutoff j.+1 (g x) = 1.
  move=> hx; rewrite /normal_top_slab_cutoff subgraph_graph_height.
  exact: normal_top_cutoff_inner (ltn0Sn j) (ltW (hSmall hx)).
have hr0 : K x -> @normal_top_cutoff_rate R h2 d j y = 0.
  move=> hx; have [v [hv eRate]] := @normal_top_cutoff_rate_coefficient
    R h2 d j y.
  have [c [_ hDer]] := @normal_top_cutoff_differential_bound R.
  have [_ hIn _] := hDer j.+1 (Y (set_val y)) v (ltn0Sn j) hv.
  have hv0 : v = 0 by apply: hIn; rewrite hHeight; exact: hSmall hx.
  by rewrite eRate hv0 mulr0.
have [eTheta eOmega eLower] :=
  @normal_top_cutoff_test_values R h2 d psi j y.
change (tv d (@normal_top_theta R h2 d psi j) (g x) =
  normal_top_slab_cutoff j.+1 (g x) *: field psi y) in eTheta.
change (tv d (@normal_top_omega R h2 d psi j) (g x) =
  @normal_top_cutoff_rate R h2 d j y *: field psi y) in eOmega.
change (tv 0 (@normal_top_lower_test R h2 d psi j) (g x) =
  normal_top_slab_cutoff j.+1 (g x) *:
    @current_scalar_zero_form R (n + 1) (coef (dtest psi) (p (g x)))) in eLower.
rewrite eTheta eOmega eLower subgraph_graph_projection.
have [hx|hx] := pselect (K x).
  by rewrite (hb hx) (hr0 hx) scale0r !scale1r zero_formK.
have hZero : field psi y = 0.
  apply: normal_top_pullback_field_zero.
  move=> [z hz ez]; apply: hx; exists z; first by left.
  change (set_val z = p (g x)) in ez.
  by rewrite subgraph_graph_projection in ez.
have hCoef : coef (dtest psi) x = 0.
  apply: normal_top_coefficient_support => hDx.
  by apply: hx; exists (point x); first right.
split.
- by rewrite hZero scaler0.
- by rewrite hZero scaler0.
rewrite hCoef -linearZ.
change (zero_form_value
  (@zero_form R X R^o (normal_top_slab_cutoff j.+1 (g x) * 0)) = 0).
by rewrite zero_formK mulr0.
Qed.

End SubgraphGraphCutoffValues.
