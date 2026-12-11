(** Federer (1969), 4.5.9 (1), pp. 486–487. The graph differential
    pulls the lower coordinate covectors back to the source coordinates
    and pulls the last coordinate covector back to Df. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom NormDifferentialUP InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps
  EuclideanCartesianLinear ExteriorGrading
  FiniteExteriorPowers AlternatingForms AlternatingPairing AlternatingDual
  ExteriorIndices ExteriorDeterminant CovectorProducts OneFormProducts
  OneFormIdentification OneFormLinear
  CovectorProductNaturality DualityBasis
  EuclideanCoordinateForms NormalTopSlab NormalTopForms
  SubgraphGraphMap SubgraphGraphDifferential SubgraphGraphOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphGraphCoordinateForms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation c := (@coordinate_basis R n).
Local Notation top := (e_lambda c (ord_tuple n)).
Local Notation lower := (@normal_top_lower_covector R h2 n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation DG D := (iota + hom_comp (@subgraph_vertical R n) D).

(** Source for [subgraph_graph_differential_block]: the expansion of
    Dg in Federer 4.5.9 (1), p. 486, in the coordinates used to evaluate
    the forms in the observations on p. 487. Supporting lemma. *)
Lemma subgraph_graph_differential_block (D : Hom Z R^o) v :
  (DG D) v = @euclidean_block_join R n 1 (v, [ffun => D v]).
Proof. by rewrite hom_addE hom_compE euclidean_block_join_sum. Qed.

(** Source for [subgraph_graph_differential_lower]: the lower
    covector pulls back to the unit coordinate volume because
    Y_i o g = X_i, Federer 4.5.9, p. 487. Supporting lemma. *)
Lemma subgraph_graph_differential_lower (D : Hom Z R^o) :
  A_m_dual (hom_as_linear (DG D)) lower =
  omega_lambda h2 (@euclidean_coordinate_form R n) (Lambda_top n).
Proof.
rewrite /normal_top_lower_covector /omega_lambda /=.
rewrite one_forms_wedge_natural.
congr (one_forms_wedge _ _ _ _); apply: funext => i.
rewrite /= !tnth_map !tnth_ord_tuple.
apply: one_hom_injective; apply: hom_ext => v.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear (DG D)) [tuple v] = [tuple (DG D) v]
  by apply: val_inj.
rewrite /euclidean_coordinate_form !one_formE.
change ((DG D) v (lshift 1 i) = v i).
by rewrite subgraph_graph_differential_block euclidean_block_join_left.
Qed.

(** Source for [subgraph_graph_differential_last]: Y_(n+1) o g = f,
    so the last covector pulls back to Df in the observations following
    Federer 4.5.9 (1), p. 487. Supporting lemma. *)
Lemma subgraph_graph_differential_last (D : Hom Z R^o) :
  A_m_dual (hom_as_linear (DG D)) last = one_form D.
Proof.
apply: one_hom_injective; apply: hom_ext => v.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear (DG D)) [tuple v] = [tuple (DG D) v]
  by apply: val_inj.
rewrite /normal_top_last_covector /euclidean_coordinate_form !one_formE.
change ((DG D) v (rshift n (ord0 : 'I_1)) = D v).
by rewrite subgraph_graph_differential_block euclidean_block_join_right ffunE.
Qed.

(** Source for [subgraph_graph_orientation_lower]: the oriented graph
    vector evaluates to 1 on DY_1 ^ ... ^ DY_n, as used in the two
    first action identities in Federer 4.5.9, p. 487. Supporting lemma. *)
Lemma subgraph_graph_orientation_lower (f : Z -> R) x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  pairing (subgraph_graph_orientation f x) lower = 1.
Proof.
move=> hD; rewrite (subgraph_graph_orientation_value hD).
rewrite -A_m_dual_pairing subgraph_graph_differential_lower.
exact: (@top_dual_pair R h2 Z n c (@euclidean_coordinate_form R n)
  (@euclidean_coordinate_form_dual R n)).
Qed.

End SubgraphGraphCoordinateForms.
