(** Federer (1969), 4.5.8, pp. 481-482: the slices <S,p,x> of the last
    conclusion "T = E^n restricted gamma with gamma(x) =
    <S,p,x>(Y_{n+1}) for L^n almost all x".
    This file proves that p is locally Lipschitzian and that a locally
    normal S is locally flat (4.1.12, p. 368, with 4.1.17), so that the
    slices <S,p,x> of 4.3.1, p. 437, are defined; it defines
    gamma(x) = <S,p,x>(Y_{n+1}) with the 4.1.5 extension of
    NormalTopFunctional.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormFiniteLinearBound NormRegularity
  NormRegularityOperations NormLocalLipschitzScalarProduct LipschitzUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates AlternatingForms ExteriorGrading
  CurrentCoefficientNorms MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion NormalCurrentsUP
  FlatCurrentsUP LocallyNormalScalarContraction CurrentNormalOriginalFlat
  MapSliceDefinition MapSliceLocalFlat
  NormalTopSlab NormalTopSlabForm NormalTopStatement NormalTopFunctional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSliceBasic.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation lflat S := (@is_locally_flat_current R h2 (n + 1) n setT hU S).
Local Notation p := (@normal_top_projection R n).

(** Source for [normal_top_projection_lipschitz]: p is locally
    Lipschitzian (it is linear), as needed for the slices <S,p,x> of
    4.3.1, p. 437, used in Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_projection_lipschitz :
  @is_locally_metric_lipschitz R XT ZT setT p.
Proof.
apply: (@norm_class_one_locally_metric_lipschitz R X Z NX NZ hNX hNZ).
apply: (@norm_class_firstP R X Z NX NZ hNX hNZ _ _).1.
apply: norm_class_linear; first exact: hU.
exact: (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p).
Qed.

(** Source for [normal_top_locally_flat]: S in N_n^loc(R^{n+1}) lies in
    F_n^loc(R^{n+1}), Federer 4.1.12, p. 368, and 4.1.17, p. 374
    (S restricted gamma is normal for gamma in D^0, hence flat), as used
    for <S,p,x> in 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_locally_flat (S : C n) :
  @is_locally_normal_current R h2 (n + 1) setT hU n S -> lflat S.
Proof.
move=> hS gamma; apply: current_normal_original_flat.
exact: locally_normal_compact_scalar_contraction.
Qed.

(** Source for [normal_top_slice]: "<S,p,x>", the slice of the locally
    flat S by p at x, Federer 4.5.8, p. 481, defined in 4.3.1, p. 437
    (map_slice_local with m = n, k = 0).  Definition. *)
Definition normal_top_slice (S : C n) (hS : lflat S) (y : Z) : C 0 :=
  @map_slice_local R h2 (n + 1) n 0 setT hU p normal_top_projection_lipschitz
    S hS y.

(** Source for [normal_top_height_function]: the coordinate function
    Y_{n+1} on R^{n+1}, Federer 4.5.8, p. 481, as a real function on
    the domain of the currents.  Definition. *)
Definition normal_top_height_function (x : current_domain R (n + 1) setT) :
  R := @normal_top_height R n (set_val x).

(** Source for [normal_top_slice_height]: "gamma(x) = <S,p,x>(Y_{n+1})",
    Federer 4.5.8, p. 481, with the value of the 0-current <S,p,x> at
    the unbounded function Y_{n+1} given by the 4.1.5 extension
    (normal_top_extension).  Definition. *)
Definition normal_top_slice_height (S : C n) (hS : lflat S) (y : Z) : R :=
  normal_top_extension (normal_top_slice hS y) normal_top_height_function.

End NormalTopSliceBasic.
