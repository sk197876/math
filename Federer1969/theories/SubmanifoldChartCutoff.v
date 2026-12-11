(** Federer (1969), 4.1.31(2), p.389:
    choose the actual scalar test gamma
    supported in the original precompact chart
    and equal to one near b.
    The resulting current is flat and
    its boundary stays outside the plateau. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms AlternatingZero
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentBoundary
  CurrentContraction SmoothTestSpaces SmoothCompactSet CurrentNeighbourhoodCutoff
  FlatCurrentsUP CurrentScalarLocalConstancyCutoff SubmanifoldCompactChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SubmanifoldChartCutoff.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Variable Gamma : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU Gamma.
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU Gamma) `<=` U `\` B.
Hypothesis hManifold : forall x,T x->@current_support R h2 n U hU m Gamma x->B x.
Local Notation Scalar := (@current_test_space R h2 n U hU 0%N).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N)).
Local Notation Cut := (fun gamma : Scalar=>
  @current_contraction R h2 n 0%N m U hU (inc gamma) Gamma).

(** Source for [submanifold_chart_cutoff_exists]:
    the exact scalar-localisation data preceding
    Phi's pushforward in 4.1.31(2).
    Local flatness supplies the actual
    flat membership; all support and
    plateau conditions are derived internally.
    See Federer 4.1.31(2), p. 389. *)
Theorem submanifold_chart_cutoff_exists :
  exists gamma : Scalar, exists W : set X,
    @open XT W /\ W b /\ W `<=` T /\
    @current_test_support R h2 n 0%N U hU gamma `<=` T /\
    (forall x,W x->@current_test_value R h2 n U hU 0%N gamma x=@zero_form R X R^o 1) /\
    @is_flat_current R h2 n m U hU (Cut gamma) /\
    @current_support R h2 n U hU m (Cut gamma) `<=` B `&` T /\
    @current_support R h2 n U hU j (@current_boundary R h2 n j U hU (Cut gamma))
      `<=` (B `&` T) `\` W /\
    forall alpha : @current_test_space R h2 n U hU m,
      @current_test_support R h2 n m U hU alpha `<=` W ->
      @current_value R h2 n U hU m (Cut gamma) alpha=
        @current_value R h2 n U hU m Gamma alpha.
Proof.
have hT : @open XT T := (@inner_norm_openP R X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) T).1 (compact_coordinate_target_open hPatch).
have hTU : T `<=` U.
  exact (subset_trans (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) T)
    (compact_coordinate_target_closure_inside hPatch)).
have hbT := compact_coordinate_base hPatch.
pose K := @smooth_compact_singleton R X NX hNX U b (@hTU b hbT).
have hKT : smooth_compact_carrier K `<=` T.
  by move=> x ->; exact: hbT.
have [gamma [hSupport [W [hW [hKW [hWT hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n U hU K T hT hKT hTU.
have hData := @current_scalar_local_constancy_cutoff R h2 n j U hU B Gamma gamma
  T W hLocal hBoundary hManifold hSupport hW hOne.
exists gamma,W; split; first exact: hW.
split; first exact: @hKW b (erefl b).
split; first exact: hWT.
split; first exact: hSupport.
split; first exact: hOne.
exact: hData.
Qed.
End SubmanifoldChartCutoff.
