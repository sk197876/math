(** Federer (1969), 4.3.3, p. 440: slicing by the inclusion of an
    open set agrees with ambient slicing followed by restriction.
    The support lies in the open set throughout the computation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP CurrentApproximationOpenRestriction
  CurrentSpaces CurrentPointEvaluation CurrentOpenRestriction FlatCurrentsUP
  MapSliceBallForm MapSliceDefinition SlicePropertiesOpenContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceTopOpenInclusion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation hIncl := (fun (x : X) (_ : U x) => Logic.I).
Local Notation CU d := (@current_space R h2 n U hU d).
Local Notation CF d := (@current_space R h2 n Full hFull d).
Local Notation ext d := (@current_open_test_extension R h2 n d
  U Full hU hFull hIncl).
Local Notation res d := (@current_open_restriction R h2 n d
  U Full hU hFull hIncl).
Local Notation ident := (fun x : X => x).
Variable hIdF : @is_locally_metric_lipschitz R XT XT Full ident.
Variable hIdU : @is_locally_metric_lipschitz R XT XT U ident.
Local Notation sliceF P hP y S :=
  (@is_map_slice_at R h2 n n 0 Full hFull ident hIdF P hP y S).
Local Notation sliceU T hT y S :=
  (@is_map_slice_at R h2 n n 0 U hU ident hIdU T hT y S).

(** Source for [slice_top_inclusion_restrict]: ambient reduction of
    Federer's inclusion formula 4.3.3, p. 440. The scalar limits of
    4.3.1, p. 437, agree by the open restriction in the proof of
    4.3.2(7), p. 440. The formula holds at each point where the
    ambient limit exists. Supporting lemma. *)
Lemma slice_top_inclusion_restrict (P : CF n) (S : CF 0) (y : X)
    (hP : @is_flat_current R h2 n n Full hFull P)
    (hT : @is_flat_current R h2 n n U hU (res n P)) :
  (forall z, @current_support R h2 n Full hFull n P z -> U z) ->
  sliceF P hP y S -> sliceU (res n P) hT y (res 0 S).
Proof.
move=> hSupp hSlice psi.
rewrite current_open_restriction_evaluation.
pose hLocal := @metric_local_lipschitz_domain_restriction R XT XT
  Full U ident hIncl hIdF.
have -> : hIdU = hLocal := Prop_irrelevance _ _.
have hQ r :
    @current_value R h2 n U hU 0
      (@map_slice_ball_quotient R h2 n n 0 U hU ident hLocal (res n P) hT y r)
      psi =
    @current_value R h2 n Full hFull 0
      (@map_slice_ball_quotient R h2 n n 0 Full hFull ident hIdF P hP y r)
      (ext 0 psi).
  rewrite /map_slice_ball_quotient /hLocal !current_value_scale.
  rewrite (@slice_open_form_contraction R h2 n n 0 Full U hFull hU hIncl
    ident hIdF P hP hT (map_slice_ball_form h2 y r)
    (map_slice_ball_form_baire h2 y r) hSupp).
  by rewrite current_open_restriction_evaluation.
rewrite (funext hQ).
exact: (hSlice (ext 0 psi)).
Qed.
End SliceTopOpenInclusion.
