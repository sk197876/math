(** Federer (1969), 4.2.26, p. 430. The polyhedral approximant
    used in the flattening argument is carried by finitely many
    affine planes of its own dimension. *)
From Stdlib Require Import List.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals finmap.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormDifferentialUP NormOpenDomainLaws AffineSubspaceSpace
  FiniteIndependence
  ConvexHull
  CurrentSpaces CurrentDirac DiracCurrentBounds CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentSimplexFrame PolyhedralCurrentGenerators
  NondegenerateSimplexPlane PolyhedralCurrentUnion PolyhedralCurrentAlgebra
  PolyhedralFinitePlaneCover
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions NormalTopCoefficient
  NuRepresentativeZeroPoints NuRepresentativeZeroDecomposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_polyhedral_cover_list_member]: the finite
    family in the 4.2.26, p. 430, plane reduction can be listed
    using the project’s fixed finite enumeration. *)
Local Lemma nu_polyhedral_cover_list_member (X : eqType)
    (s : seq X) x : x \in s -> List.In x s.
Proof.
elim: s => [|y s ih]; first by rewrite in_nil.
rewrite in_cons=> /orP [/eqP e|h].
  left; exact: esym e.
by right; apply: ih.
Qed.

(** Source for [nu_polyhedral_affine_cover]: the finite affine
    family in the second reduction of Federer 4.2.26, p. 430,
    applied to the approximant of 4.2.20. *)
Lemma nu_polyhedral_affine_cover (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (T : @current_space R h2 n setT (@normal_top_base_interior R n) m) :
  @is_integral_polyhedral_current R h2 n m setT
    (@normal_top_base_interior R n) T ->
  exists D : seq (set (R_n R n)),
    (forall A, List.In A D -> @is_affine_subspace_dim R (R_n R n) m A) /\
    @current_support R h2 n setT (@normal_top_base_interior R n) m T
      `<=` [set x | exists A, List.In A D /\ A x].
Proof.
pose X := R_n R n.
pose hU := @normal_top_base_interior R n.
case: m T => [|j] T hP.
- have hRect := integral_current_is_rectifiable
    (integral_polyhedral_current_is_integral hP).
  have [K [F [z [_ hSum]]]] :=
    @nu_rectifiable_zero_point_coefficients R h2 n setT hU T hRect.
  have hPlanes (x : X) : exists A : set X,
      @is_affine_subspace_dim R X 0%N A /\ A x.
    pose v := fun _ : 'I_1 => x.
    have hV : @is_nondegenerate_current_simplex R n 0%N v.
      move=> c _ i; have hi := ltn_ord i; by rewrite ltn0 in hi.
    have [A [hA hIn]] := @nondegenerate_simplex_plane_exists R n 0%N v hV.
    exists A; split=> //; apply: hIn.
    apply: convex_hull_includes; by exists ord0.
  have [A hA] := choice hPlanes.
  pose points : seq F := enum (predT : pred F).
  pose D := List.map (fun i : F => A (val i)) points.
  exists D; split.
    move=> B /List.in_map_iff [i [<- _]].
    exact: (hA (val i)).1.
  rewrite hSum /nu_zero_point_sum.
  elim/big_rec : _ => [|i S _ hS].
    move=> x hx.
    have h0 := (@current_empty_support_iff_zero R h2 n 0%N
      setT hU 0).2 erefl.
    by case: (h0 x hx).
  move=> x hx.
  have hSplit := @current_support_linear_union R h2 n 0%N setT hU
    ((z (val i))%:~R) (@dirac_current R h2 n setT hU (val i)) S x hx.
  case: hSplit=> [hp | hp]; last exact: hS x hp.
  have -> := @dirac_current_support_subset R h2 n setT hU (val i) I x hp.
  exists (A (val i)); split; last exact: (hA (val i)).2.
  apply: List.in_map.
  apply: nu_polyhedral_cover_list_member; by rewrite /points mem_enum.
pose hV := fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X
    (inner_norm (@euclidean_inner_productP R n)) x.
move: T hP; rewrite (Prop_irrelevance (@normal_top_base_interior R n) hV) =>
  T hP.
have [K hK] := hP.
have hReal := @integral_polyhedral_current_is_polyhedral
  R h2 n j.+1 setT hV K T hK.
have [q [A [hA [_ hCover]]]] :=
  @real_polyhedral_finite_plane_cover R h2 n j K T hReal.
pose D := List.map A (enum 'I_q).
exists D; split.
  move=> B /List.in_map_iff [i [<- _]]; exact: hA.
move=> x hx; have [i hi] := hCover x hx.
exists (A i); split=> //.
apply: List.in_map.
apply: nu_polyhedral_cover_list_member; by rewrite mem_enum.
Qed.
