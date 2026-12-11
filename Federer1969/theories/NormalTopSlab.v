(** Federer (1969), 4.5.8, p. 481: the maps p and Y_{n+1} on R^{n+1}
    and the cutoffs beta_j o Y_{n+1} of the proof.
    In 4.5.8, p : R^{n+1} -> R^n is the projection p(y) =
    (y_1,...,y_n) and Y_{n+1} is the last coordinate function (1.1.2,
    4.1.6); the proof uses S_j = S restricted (beta_j o Y_{n+1}).
    R^{n+1} is R_n R (n+1), with the block identification of 2.6.5
    used in 4.3.7.  This file defines p and Y_{n+1} as linear maps,
    the cutoffs beta_j o Y_{n+1}, proves that the cutoffs are of class
    infinity on R^{n+1}, and computes their differentials by the chain
    rule: D(beta_j o Y_{n+1})(x) = beta_j'(Y_{n+1}(x)) DY_{n+1}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialLinear NormDifferentialChain NormHigherCurveDerivativeUP
  ContinuousMultilinearUP NormClassHigherUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EuclideanBlockLinearMaps SliceGraphMaps NormalTopCutoff
  NormalTopCutoffBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NormalTopSlab.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).

(** Source for [normal_top_projection]: "p" of Federer 4.5.8, p. 481,
    p(y) = (y_1,...,y_n) for y in R^{n+1} (as in 4.3.7, p. 443, with the
    block identification of 2.6.5).  Definition. *)
Definition normal_top_projection : Hom X (R_n R n) :=
  @euclidean_first_block_map R n 1.

(** Source for [normal_top_height]: the coordinate function Y_{n+1} of
    R^{n+1} in Federer 4.5.8, p. 481 (coordinate functions Y_i of 1.1.2,
    p. 12, used as forms in 4.1.6).  Definition, as a linear map. *)
Definition normal_top_height : Hom X R^o :=
  hom_comp (@normal_top_line_coordinate R) (@euclidean_last_block_map R n 1).

(** Source for [normal_top_height_value]: Y_{n+1}(y) = y_{n+1}, the
    last coordinate, Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_height_value x : normal_top_height x = x (rshift n ord0).
Proof. by rewrite /normal_top_height hom_compE /= !ffunE. Qed.

(** Source for [normal_top_height_bounded]: |Y_{n+1}(y)| <= C |y|, the
    continuity of the linear map Y_{n+1} used for DY_{n+1} in Federer
    4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_height_bounded :
  norm_bounded_linear NX NA normal_top_height.
Proof.
apply: norm_bounded_linear_compose; first exact: slice_graph_last_bounded.
exists 1; split; first exact: ler01.
by move=> h; rewrite mul1r normal_top_line_norm.
Qed.

(** Source for [normal_top_slab_cutoff]: the function beta_j o Y_{n+1}
    on R^{n+1}, with S_j = S restricted (beta_j o Y_{n+1}), Federer
    4.5.8, p. 481.  Definition (beta_j as in NormalTopCutoff.v). *)
Definition normal_top_slab_cutoff (j : nat) (x : X) : R :=
  normal_top_cutoff j (normal_top_height x).

(** Source for [normal_top_slab_cutoff_class]: beta_j o Y_{n+1} is of
    class infinity on R^{n+1}, so that S restricted (beta_j o Y_{n+1})
    is defined by 4.1.7, p. 355, in Federer 4.5.8, p. 481.  Supplied
    proof detail (composition with a linear map). *)
Lemma normal_top_slab_cutoff_class j k :
  norm_class hNX hNA (fun _ => True) (normal_top_slab_cutoff j) k.
Proof.
rewrite /normal_top_slab_cutoff.
have h := (@norm_class_precompose_linear R X R^o R^o NX NA NA hNX hNA hNA
  (fun _ => True) (normal_top_cutoff j) normal_top_height k
  normal_top_height_bounded (@normal_top_cutoff_class R j k)).
exact h.
Qed.

(** Source for [normal_top_slab_cutoff_differential]: "dS_j = (dS)
    restricted (beta_j o Y_{n+1}) - S restricted (beta_j' o Y_{n+1})
    DY_{n+1}", Federer 4.5.8, p. 481, rests on D(beta_j o Y_{n+1})(x) =
    beta_j'(Y_{n+1}(x)) DY_{n+1}.  Direct formalisation by the chain
    rule (3.1.1), for every derivative coefficient v of beta_j. *)
Lemma normal_top_slab_cutoff_differential j x v :
  has_norm_differential NA NA (fun _ => True) (normal_top_cutoff j)
    (normal_top_height x) (@scalar_coefficient_linear_map R R^o v) ->
  has_norm_differential NX NA (fun _ => True) (normal_top_slab_cutoff j) x
    (hom_comp (@scalar_coefficient_linear_map R R^o v) normal_top_height).
Proof.
move=> hD.
have hY : has_norm_differential NX NA (fun _ => True) normal_top_height x
    normal_top_height.
  apply: (norm_differential_linear hNX hNA); last first.
    exact: normal_top_height_bounded.
  by exists 1; split; first exact: ltr01.
have hC := norm_differential_chain hNX hNA hNA hY hD.
have -> : (fun _ : X => True) =
    (fun y => (fun _ : X => True) y /\ (fun _ : R^o => True)
      (normal_top_height y)).
  by apply: funext=> y; apply: propext.
exact: hC.
Qed.

End NormalTopSlab.
