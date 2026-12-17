(** Federer (1969), 4.3.11, p. 449: localize the weighted current
    in a finite family of submersion charts. The coefficients are
    the compact smooth partition from 3.1.13, pp. 224–226, with the
    compact selection used in 4.1.1, p. 345. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormRegularity
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  FiniteCoordinates SmoothCompactSet SmoothCompactPartitionUP CompactSupportFunctionUP
  FiniteNormSmoothPartitionExistence SmoothPartitionCompactSelection FiniteFamilySumUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Partition.
Variable R : realType.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation sp a := (@real_function_support R XT a).
Variable (Phi : set (set XT)) (P : set XT).

(** Source for [slice_transverse_finite_partition]: retain the
    actual scalar weights of the finite chart calculation in
    Federer 4.3.11, p. 449. Their sum is one on the compact
    region carrying the weighted current. *)
Theorem slice_transverse_finite_partition :
  (forall W,Phi W -> open W) -> compact P -> P `<=` \bigcup_(W in Phi) W ->
  exists (I : finType) (W : I -> set XT) (v : I -> X -> R),
    (forall x, P x -> \sum_(i : I) v i x = 1) /\
    forall i, [ /\ Phi (W i), compact (sp (v i)), sp (v i) `<=` W i &
      norm_class_all_orders hNX (@scalar_absolute_value_norm R) Full (v i)].
Proof.
move=> hOpen hP hCover.
pose U := \bigcup_(W in Phi) W.
pose K := @Build_smooth_compact_set R X NX hNX U P hCover hP.
have [J [A [v [_ [hPart hAssigned]]]]] := @finite_norm_smooth_partition_exists R X NX hNX N
  (@coordinate_basis R N) (@coordinate_basisP R N) Phi hOpen.
have [I [hI hInactive]] := @smooth_partition_compact_active_selection R X NX hNX U J A v hPart K.
have hAssign (i : I) : exists W : set XT, Phi W /\ sp (v (val i)) `<=` W.
  exact: (hAssigned (val i) (hI (val i) (valP i))).
have [W hW] := choice hAssign.
exists [the finType of (I : Type)], W, (fun i=>v (val i)); split.
- move=> x hx.
  have h := (smooth_partition_sum_one hPart) x (hCover x hx) I hI (hInactive x hx).
  by rewrite big_seq_fsetE in h; exact: esym h.
move=> i; have hi := hI (val i) (valP i).
split; [exact: (hW i).1|exact: (smooth_partition_compact_support hPart hi)|exact: (hW i).2|].
exact: (smooth_partition_global_class hPart hi).
Qed.
End Partition.
