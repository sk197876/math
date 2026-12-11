(** Federer (1969), 5.2.9, p. 545, with 3.2.47, p. 282: for each
    b in R^m - {0} there are a neighbourhood V of b and a map
    R : V -> O(m) of class infinity with <e_1, R(x)> = |x|^(-1) x for
    x in V; hence x . <w, R(x)> = |x| w_1 for w in R^m. The map is
    R(x) = F(|x|^(-1) x), where F is the local section of 3.2.47
    built on the basis e_j, e_2, ..., e_1, ..., e_m obtained from the
    standard basis by exchanging e_1 and a coordinate vector e_j with
    b_j <> 0. Federer's first basis vector e_1 is therefore e_j here,
    and the identity reads x . <w, R(x)> = |x| w_j. *)
From mathcomp Require Import all_boot all_order all_algebra fingroup perm boolp
  classical_sets reals.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerProductUP InnerNorm
  InnerNormalization HilbertFormCompactness RealNormUP NormDifferentialUP
  NormClassOneUP Bilinear LinearBasis FiniteIndependence FiniteBasisComparison
  PartialFunctionUP OrthonormalFamilies OrthogonalMaps CoordinateProjection
  EuclideanLinearMaps EuclideanStiefelInnerSplitting EuclideanCoordinateTopology
  ExteriorAlgebra IndependentProducts HomInner HomInnerCoordinates
  EuclideanHomInnerCharts NormRegularity NormRegularityOperations
  NormRegularityLinearMaps InnerNormalizationSmooth SphericalOrthogonalSectionUP
  SphericalOrthogonalSection SphericalOrthogonalSectionValues
  SphericalOrthogonalSectionSmooth EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalFrame.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n.+1).
Local Notation ip := (@euclidean_inner_productP R n.+1).
Local Notation dot := (@euclidean_inner_product R n.+1).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation eps := (@coordinate_basis R n.+1).
Local Notation hip := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation NH := (inner_norm hip).
Local Notation hNH := (inner_norm_real_norm hip).
Local Notation punctured := (fun x : X => is_true (x != 0)).

(** Source for [frame_column_map]: evaluation L |-> L(e_i) on
    Hom(R^m, R^m), used for the columns of R(x) in Federer 5.2.9,
    p. 545. *)
Definition frame_column_map (i : 'I_n.+1) : Hom (Hom X X) X :=
  @HomMap R (Hom X X) X (fun L => L (eps i))
    (introT (asboolP _) (fun c L M => erefl)).

(** Source for [frame_column_bounded]: |L(e_i)| <= |L| for the
    norm of 1.7.9, p. 35, on Hom(R^m, R^m); supporting Federer
    5.2.9, p. 545. *)
Lemma frame_column_bounded (i : 'I_n.+1) :
  norm_bounded_linear NH N (frame_column_map i).
Proof.
exists 1; split; first exact: ler01.
move=> L; rewrite mul1r.
change (N (L (eps i)) <= NH L).
have hSum := @hom_inner_orthonormal_sum R X X dot dot ip ip n.+1 eps
  (@coordinate_basisP R n.+1) n.+1 eps (@coordinate_basisP R n.+1)
  (@euclidean_coordinate_orthonormal_family R n.+1) L L.
have hSq : N (L (eps i)) ^+ 2 <= NH L ^+ 2.
  rewrite (inner_norm_sqr ip) (inner_norm_sqr hip).
  change (dot (L (eps i)) (L (eps i)) <=
    hom_inner ip ip (@coordinate_basisP R n.+1) L L).
  rewrite hSum (bigD1 i) //= lerDl.
  apply: sumr_ge0=> k _; rewrite -(inner_norm_sqr ip); exact: sqr_ge0.
by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative.
Qed.

Variable j : 'I_n.+1.

(** Source for [frame_basis]: the standard basis with e_1 and e_j
    exchanged; its first vector plays the role of Federer's e_1 in
    5.2.9, p. 545. *)
Definition frame_basis (i : 'I_n.+1) : X := eps (tperm ord0 j i).

(** Source for [frame_basis_first]: the first vector of the basis is
    e_j, Federer 5.2.9, p. 545. *)
Lemma frame_basis_first : frame_basis ord0 = eps j.
Proof. by rewrite /frame_basis tpermL. Qed.

(** Source for [frame_basisP]: the permuted standard basis is a
    basis, by 1.1.2, p. 10. *)
Lemma frame_basisP : is_basis frame_basis.
Proof.
exact: (@basis_reindex R 'I_n.+1 'I_n.+1 X eps (@coordinate_basisP R n.+1)
  (tperm ord0 j) (tperm ord0 j) (tpermK ord0 j) (tpermK ord0 j)).
Qed.

(** Source for [frame_basis_orthonormal]: the permuted standard
    basis is orthonormal, supporting 3.2.47, p. 282. *)
Lemma frame_basis_orthonormal : orthonormal_family dot frame_basis.
Proof.
move=> i k; rewrite /frame_basis (@euclidean_coordinate_orthonormal_family R).
by rewrite (inj_eq (@perm_inj _ (tperm ord0 j))).
Qed.

(** Source for [frame_cone_member]: if u_j <> 0, then
    u, e_2, ..., e_m (in the permuted basis) are independent, so their
    exterior product is nonzero and u lies in the set U of 3.2.47,
    p. 282. *)
Lemma frame_cone_member (u : X) :
  u j != 0 -> spherical_frame_cone frame_basis u.
Proof.
move=> hu.
have hInd : finite_independent (spherical_frame_input frame_basis u).
  move=> c hc.
  have hCoord : \sum_i c i * spherical_frame_input frame_basis u i j = 0.
    have h := congr1 (fun v : X => v j) hc.
    rewrite /= sum_ffunE ffunE in h.
    move: h; under eq_bigr do rewrite ffunE; by [].
  have hOthers i : i != ord0 -> spherical_frame_input frame_basis u i j = 0.
    move=> hi; rewrite /spherical_frame_input (negbTE hi) /frame_basis.
    rewrite /coordinate_basis ffunE.
    case: eqP=> // hji; exfalso; move/eqP: hi; apply.
    by rewrite -(tpermK ord0 j i) -hji tpermR.
  have hc0 : c ord0 = 0.
    rewrite (bigD1 ord0) //= big1 ?addr0 in hCoord.
      move: hCoord; rewrite /spherical_frame_input eqxx=> /eqP.
      by rewrite mulf_eq0 (negbTE hu) orbF=> /eqP.
    by move=> i hi; rewrite hOthers ?mulr0.
  have hTerm i : c i *: spherical_frame_input frame_basis u i =
      c i *: frame_basis i.
    case: (eqVneq i ord0)=> [->|hi]; first by rewrite hc0 !scale0r.
    by rewrite /spherical_frame_input (negbTE hi).
  move: hc; under eq_bigr=> i _ do rewrite hTerm.
  exact: (finite_basis_independent frame_basisP).
exact: (@independent_word_nonzero R (euclidean_two_nonzero R) X n.+1
  (spherical_frame_input frame_basis u) hInd).
Qed.
End LocalFrame.

Section LocalFrameExists.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n.+1).
Local Notation ip := (@euclidean_inner_productP R n.+1).
Local Notation dot := (@euclidean_inner_product R n.+1).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation eps := (@coordinate_basis R n.+1).
Local Notation hip := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation NH := (inner_norm hip).
Local Notation hNH := (inner_norm_real_norm hip).
Local Notation punctured := (fun x : X => is_true (x != 0)).

(** Source for [sphere_local_frame]: Federer 5.2.9, p. 545, the
    construction "(see 3.2.47) for each b in R^m - {0} a neighbourhood
    V of b in R^m and an analytic map R : V -> O(m) with
    <e_1, R(x)> = |x|^(-1) x for x in V". The map is of class infinity
    (analyticity is not needed), the role of e_1 is played by e_j, and
    the conclusion includes the identity x . <w, R(x)> = |x| w_j and
    the class of the columns <e_i, R(x)>. *)
Theorem sphere_local_frame (b : X) : b != 0 ->
  exists (j : 'I_n.+1) (V : X -> Prop) (Rf : X -> Hom X X),
    V b /\ (forall x, V x -> x != 0) /\
    (forall x, V x -> norm_domain_interior N V x) /\
    norm_class_all_orders hN hNH V Rf /\
    (forall i, norm_class_all_orders hN hN V (fun x => Rf x (eps i))) /\
    (forall x, V x -> is_orthogonal_map dot dot (hom_as_linear (Rf x))) /\
    (forall x, V x -> Rf x (eps j) = inner_normalize ip x) /\
    (forall x w, V x -> dot x (Rf x w) = N x * w j).
Proof.
move=> hb.
have [j hj] : exists j : 'I_n.+1, b j != 0.
  apply/existsP; apply: contraNT hb; rewrite negb_exists=> /forallP h.
  by apply/eqP/ffunP=> i; rewrite ffunE; apply/eqP; move: (h i); rewrite negbK.
pose e := @frame_basis R n j.
have he : is_basis e := @frame_basisP R n j.
have hON : orthonormal_family dot e := @frame_basis_orthonormal R n j.
have [F [hF [hFO hFG]]] := @spherical_orthogonal_section_smooth_representative
  R n e he hON.
pose nz := fun x : X => inner_normalize ip x.
pose V := fun x : X => x != 0 /\ spherical_frame_cone e (nz x).
pose Rf := fun x : X => F (nz x).
have hOpenP x : punctured x -> norm_domain_interior N punctured x.
  exact: (essential_kernel_punctured_interior hN).
have hNz k : norm_class hN hN punctured nz k.
  have hBound : norm_bounded_linear N N (hom_of_linear (linear_id X)).
    exists 1; split; first exact: ler01.
    by move=> x; rewrite hom_of_linearE mul1r.
  have hId := @norm_class_linear R X X N N hN hN punctured
    (hom_of_linear (linear_id X)) k hOpenP hBound.
  have hE : forall x, punctured x -> hom_of_linear (linear_id X) x = x.
    by move=> x _; rewrite hom_of_linearE.
  have hI := norm_class_domain_agreement hE hId.
  exact: (inner_normalize_norm_class hI).
have hRf k : norm_class hN hNH V Rf k.
  exact: (@norm_class_composition R X X (Hom X X) N N NH hN hN hNH
    punctured (spherical_frame_cone e) nz F k (hNz k) (hF k)).
have hV x : V x -> norm_domain_interior N V x.
  move=> hx; exact: (@norm_class_continuous R X (Hom X X) N NH hN hNH V Rf 0%N
    (hRf 0%N) x hx).1.
have hFirst x : V x -> Rf x (eps j) = nz x.
  move=> [hx hc].
  have hPatch : spherical_frame_patch e (nz x).
    by split=> //; exact: inner_normalize_norm.
  rewrite -(spherical_orthogonal_section_domain he) in hPatch.
  have [L hL] := hPatch.
  rewrite /Rf (hFG _ _ hL) -(@frame_basis_first R n j).
  exact: (spherical_section_first_vector hL).
have hOrth x : V x -> is_orthogonal_map dot dot (hom_as_linear (Rf x)).
  by move=> [_ hc]; exact: hFO.
exists j, V, Rf; split.
  split; first exact: hb.
  apply: (@frame_cone_member R n j).
  rewrite /nz /inner_normalize ffunE mulf_eq0 negb_or hj andbT invr_eq0.
  by rewrite (inner_norm_eq0 ip).
split; first by move=> x [].
split; first exact: hV.
split; first by move=> k; exact: hRf.
split.
  move=> i k.
  exact: (@norm_class_postcompose_linear R X (Hom X X) X N NH N hN hNH hN V Rf
    (@frame_column_map R n i) k (@frame_column_bounded R n i) (hRf k)).
split; first exact: hOrth.
split; first exact: hFirst.
move=> x w hx.
have hx0 : x != 0 := hx.1.
have hxe : x = N x *: nz x.
  by rewrite /nz /inner_normalize scalerA mulfV ?scale1r ?(inner_norm_eq0 ip).
have hO := hOrth x hx (eps j) w.
rewrite !hom_as_linearE (hFirst x hx) (inner_symmetric ip (eps j))
  euclidean_inner_basis in hO.
rewrite {1}hxe (bilZl (inner_bilinear ip)).
change (N x * dot (nz x) (Rf x w) = N x * w j).
by rewrite hO.
Qed.
End LocalFrameExists.
