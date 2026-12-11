(** Allard (1972), 2.8(4), printed p. 428; blueprint new:rectifiable_equiv,
    the sections in the second half of its proof. The data are an
    orthogonal graph chart of a set B (Federer 3.1.19(5), p. 231): a set T,
    the orthogonal projection p of R^n onto R^k with orthogonal adjoint j,
    and a map g of class one on the open set p[T] with p o g the identity
    of p[T] and g o p the identity of B n T. The map j o p is a member of
    G(n,k) ([graph_section_plane]).

    A pair (c, r) is admissible if r > 0 and the closed ball with centre c
    and radius 2r lies in p[T]. For such a pair, [smooth_compact_cutoff_exists]
    gives chi of class infinity with support in the open ball of radius 2r
    and equal to one near the closed ball of radius r, and the section

        F(z) = z + chi(p(z)) (g(p(z)) - z)    for z in im(j o p)

    is of class one on im(j o p), satisfies (j o p)(F(z)) = z, and
    F(j(u)) = g(u) for u in the open ball of radius r. The blueprint asks
    only for the open ball of radius 2r in p[T]; the closed ball is used so
    that the support of chi stays in a closed subset of p[T]. Countably many
    admissible pairs cover p[T] (Lindelof, Federer 2.2.4, p. 62), and the
    images of their sections cover B n T ([class_one_section_family]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric InnerProductLaws InnerProductRestriction
  HilbertFormCompactness
  InnerRestrictedNorm SubspaceCarrier TensorUP Hom LinearBasis Bilinear
  AdjointUP AdjointLaws Adjoint AdjointCriteria CoordinateProjection
  OrthogonalMaps ProjectionNorm GrassmannHomogeneousSpace GrassmannSubspaces
  OrthonormalFamilies OrthonormalProjection GrassmannAbbreviations
  NormDifferentialUP NormBoundedLinearTopology NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormClassOneUP
  NormClassOneFiniteAssembly NormClassHigherRestriction
  NormOpenDomainLaws NormCutoffProductClass
  RealNormUP NormMetric SmoothCompactSet SmoothCompactCutoffUP
  SmoothCompactCutoffExistence CompactSupportFunctionUP FiniteNormEquivalence
  EuclideanLebesgueHaar CountableOpenBaseUP CountableBaseLindelof.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardGrassmannSubspaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SectionExtension.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation Rk := (R_n R k).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hBk := (@euclidean_inner_productP R k).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation hbk := (@coordinate_basisP R k).
Local Notation Nn := (inner_norm hBn).
Local Notation Nk := (inner_norm hBk).
Local Notation hNk := (inner_norm_real_norm hBk).
Local Notation RnM := (inner_metric_space hBn).
Local Notation RkM := (inner_metric_space hBk).
Local Notation Abs := (scalar_absolute_value_norm R).

(** Source for [graph_projection_adjoint_form]: Federer 3.1.19(5), p. 231:
    the orthogonal projection p with orthogonal adjoint j is the orthonormal
    frame projector on the image of the standard basis. This identifies its
    rank without choosing another projection. Supporting lemma. *)
Lemma graph_projection_adjoint_form
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) x :
  hom_comp (hom_of_linear j) (hom_of_linear p) x =
  frame_projector hBn (fun i => j (@coordinate_basis R k i)) x.
Proof.
rewrite frame_projectorE hom_compE.
rewrite {1}(orthonormal_expansion hBk hbk
  (@coordinate_basis_orthonormal R k) (p x)).
rewrite linear_sum; apply: eq_bigr=> i _; rewrite linearZ /=.
by rewrite (Federer.InnerProductUP.inner_symmetric hBn x (j (@coordinate_basis R k i)))
  -ha (Federer.InnerProductUP.inner_symmetric hBk (p x) (@coordinate_basis R k i)).
Qed.

(** Source for [graph_projection_orthogonal_projector]: Allard 2.8(4);
    blueprint new:rectifiable_equiv: the map j o p is an orthogonal projector
    of rank k. It is the frame projector of an orthonormal family by
    [graph_projection_adjoint_form]. Supporting theorem. *)
Lemma graph_projection_orthogonal_projector
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) :
  is_orthogonal_projector hBn hbn k (hom_comp (hom_of_linear j) (hom_of_linear p)).
Proof.
have hu : orthonormal_family (@euclidean_inner_product R n)
  (fun i => j (@coordinate_basis R k i)).
  exact: orthogonal_map_orthonormal hj (@coordinate_basis_orthonormal R k).
have hQP := graph_projection_adjoint_form ha.
have hEq := hom_ext hQP.
rewrite hEq.
exact: (@frame_projector_orthogonal_projector R Rn
  (@euclidean_inner_product R n) hBn n (@coordinate_basis R n) hbn k
  (fun i => j (@coordinate_basis R k i)) hu).
Qed.

(** Source for [graph_section_plane]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: T = j o p regarded as a member of G(n,k).
    Definition. *)
Definition graph_section_plane
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) : projection_grassmann R n k :=
  projection_grassmann_of (graph_projection_orthogonal_projector hj ha).

(** Source for [graph_section_operator]: the orthogonal projection j o p as
    a linear endomorphism of the ambient Euclidean space. Definition. *)
Definition graph_section_operator (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn}) : Hom Rn Rn :=
  hom_comp (hom_of_linear j) (hom_of_linear p).
Arguments graph_section_operator p j : clear implicits.

(** Source for [graph_section_image]: the image subspace of j o p. Using the
    actual image of this linear map avoids identifying it through an opaque
    wrapper. It is definitionally the image of the orthogonal projector
    [projection_grassmannP] for the packaged [graph_section_plane].
    Definition. *)
Definition graph_section_image (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn}) :
  ModuleQuotient.subspace Rn :=  GrassmannHomogeneousSpace.linear_image_subspace
  (hom_as_linear (graph_section_operator p j)).

(** Source for [graph_projection_j_left_inverse]: Federer 3.1.19(5):
    the orthogonal adjoint graph maps obey p(j(u))=u. Supporting formula. *)
Lemma graph_projection_j_left_inverse
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) u : p (j u) = u.
Proof. exact: ((orthogonal_iff_adjoint_left_inverse hBk ha).1 hj u). Qed.

(** Source for [graph_section_operator_fixed]: Allard 2.8(4): the selected
    orthogonal projector is the identity on its actual linear image. Supporting
    formula used for the strict global section identity. *)
Lemma graph_section_operator_fixed
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p)
    (z : subspace_space (graph_section_image p j)) :
  graph_section_operator p j (subspace_val z) = subspace_val z.
Proof.
have hP := graph_projection_orthogonal_projector hj ha.
have hz : exists v, graph_section_operator p j v = subspace_val z.
  exact: (proj1 (linear_image_subspaceE
    (hom_as_linear (graph_section_operator p j)) (subspace_val z)) (subspace_valP z)).
have [v hv] := hz.
rewrite -hv.
exact: orthogonal_projector_idempotent hP v.
Qed.

(** Source for [graph_section_operatorJ]: Allard 2.8(4): the chart parameter u
    determines j(u), fixed by j o p. Supporting formula. *)
Lemma graph_section_operatorJ
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) u :
  graph_section_operator p j (j u) = j u.
Proof.
rewrite /graph_section_operator hom_compE.
by rewrite (graph_projection_j_left_inverse hj ha).
Qed.

(** Source for [graph_section_operator_memberJ]: Allard 2.8(4): j(u) belongs to
    the selected subspace im(j o p). Supporting membership formula. *)
Lemma graph_section_operator_memberJ
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p) u :
  ModuleQuotient.subspace_mem
    (graph_section_image p j) (j u).
Proof.
apply/(GrassmannHomogeneousSpace.linear_image_subspaceE
  (hom_as_linear (graph_section_operator p j)) (j u)).
exists (j u); exact: graph_section_operatorJ hj ha u.
Qed.

(** Source for [graph_section_extension]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: total cutoff extension on the exact restricted image
    subspace. For z in im(j o p), the correction is
    z + chi(p(z)) (g(p(z)) - z). Definition. *)
Definition graph_section_extension
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (g : Rk -> Rn) (chi : Rk -> R)
    (z : subspace_space (graph_section_image p j)) : Rn :=
  subspace_val z + chi (p (subspace_val z)) *:
    (g (p (subspace_val z)) - subspace_val z).
Arguments graph_section_extension p j g chi z : clear implicits.

Section CorrectedMap.
Variables (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn}).
Hypotheses
  (hj : is_orthogonal_map (@euclidean_inner_product R k)
    (@euclidean_inner_product R n) j)
  (ha : is_adjoint (@euclidean_inner_product R k)
    (@euclidean_inner_product R n) j p).
Local Notation S := (graph_section_operator p j).
Local Notation W := (graph_section_image p j).
Local Notation NW := (inner_norm (@restricted_inner_productP R Rn
  (@euclidean_inner_product R n) hBn W)).
Local Notation hNW := (inner_norm_real_norm
  (@restricted_inner_productP R Rn (@euclidean_inner_product R n) hBn W)).
Local Notation inc := (hom_of_linear (subspace_inclusion W)).
Local Notation L := (hom_of_linear (linear_comp p (subspace_inclusion W))).

(** Source for [graph_subspace_inclusion_bounded]: Federer 1.7.3: the
    restricted inner product preserves norms of subspace inclusion.
    Supporting bounded-linear lemma. *)
Lemma graph_subspace_inclusion_bounded : norm_bounded_linear NW Nn inc.
Proof.
exists 1; split; last by move=> z; by rewrite mul1r /inc hom_of_linearE restricted_inner_normE.
by [].
Qed.

(** Source for [graph_composite_projection_bounded]: Federer 3.1.19(5) and
    1.7.4: p o subspace_val is bounded linear on the restricted image domain.
    Supporting norm estimate. *)
Lemma graph_composite_projection_bounded : norm_bounded_linear NW Nk L.
Proof.
have hproj : is_orthogonal_projection
  (@euclidean_inner_product R n) (@euclidean_inner_product R k) p.
  by exists j.
exists 1; split; first by [].
move=> z; rewrite mul1r /L hom_of_linearE /=.
apply: le_trans (orthogonal_projection_norm_bound hBn hBk hproj
  (subspace_val z)) _.
by rewrite restricted_inner_normE.
Qed.

(** Source for [graph_section_extension_class_one]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: if g is class one on V, chi is class one globally,
    D is closed in V, and support(chi) lies in D, then F(z)=z+chi(pz)(g(pz)-z)
    is globally class one on the exact restricted subspace domain. The proof
    uses [norm_class_cutoff_product] with the closed support preimage of D
    under p o subspace_val. Direct formalisation. *)
Theorem graph_section_extension_class_one
    (g : Rk -> Rn) (chi : Rk -> R) (V D : set Rk)
    (hDclosed : @closed (real_norm_metric_space hNk) D)
    (hg : norm_class hNk (inner_norm_real_norm hBn) V g 1)
    (hchi : norm_class hNk Abs setT chi 1)
    (hDV : D `<=` V)
    (hchiD : @real_function_support R (real_norm_metric_space hNk) chi `<=` D) :
  norm_class_one (inner_norm
    (@restricted_inner_productP R Rn (@euclidean_inner_product R n) hBn W))
    (inner_norm hBn) setT
    (graph_section_extension p j g chi).
Proof.
have hincC : norm_class hNW (inner_norm_real_norm hBn) setT inc 1.
  exact: norm_class_linear (fun z _ => norm_full_domain_interior _ z)
    graph_subspace_inclusion_bounded.
have hLC := graph_composite_projection_bounded.
have hPD : @closed (real_norm_metric_space hNW) (L @^-1` D).
  apply: preimage_closed hDclosed=> z _.
  exact: (norm_bounded_linear_continuous hLC) z.
pose A : set (subspace_space W) := [set z | V (L z)].
have hgA : norm_class hNW (inner_norm_real_norm hBn) A
  (fun z => g (L z)) 1.
  exact: norm_class_precompose_linear hLC hg.
have hIA : norm_class hNW (inner_norm_real_norm hBn) A inc 1.
  apply: norm_class_linear.
  - move=> z hz.
    have hLc : norm_class hNW hNk setT L 1.
      exact: norm_class_linear (fun y _ => norm_full_domain_interior _ y) hLC.
    exact: (@norm_class_zero_preimage_interior R (subspace_space W) Rk Rn NW Nk Nn
      V L g (norm_class_continuous hLc) (norm_class_continuous hg) z hz).
  - exact: graph_subspace_inclusion_bounded.

have hPA : L @^-1` D `<=` A by move=> z hz; exact: hDV hz.
have hgdiff : norm_class hNW (inner_norm_real_norm hBn) A
  (fun z => g (L z) - inc z) 1.
  exact: norm_class_subtract hgA hIA.
have hcut : norm_class hNW Abs setT (fun z => chi (L z)) 1.
  exact: norm_class_precompose_linear hLC hchi.
have hzero z : ~ (L @^-1` D) z -> chi (L z) = 0.
  move=> hz.
  case: (pselect (chi (L z) = 0))=> [h|h]; first exact h.
  exfalso; apply: hz.
  apply: hchiD.
  exact: subset_closure h.
have hprod : norm_class hNW (inner_norm_real_norm hBn) setT
  (fun z => chi (L z) *: (g (L z) - inc z)) 1.
  exact: norm_class_cutoff_product hgdiff hcut hPD hPA hzero.
apply: (norm_class_firstP hNW (inner_norm_real_norm hBn) setT
  (graph_section_extension p j g chi)).1.
exact: norm_class_add hincC hprod.
Qed.

(** Source for [graph_section_extension_identity]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: if p(g(u))=u on V, D is contained in V, and the
    cutoff has support in D, then the total section satisfies (j o p)F(z)=z
    on all of im(j o p). Inside V the two correction terms cancel; outside V
    the cutoff vanishes. These support hypotheses are necessary even though
    the algebraic cancellation itself uses no positivity or small-ball bound.
    Direct formalisation. *)
Theorem graph_section_extension_identity
    (g : Rk -> Rn) (chi : Rk -> R) (V D : set Rk)
    (hg : forall u, V u -> p (g u) = u)
    (hDV : D `<=` V)
    (hchiD : @real_function_support R (real_norm_metric_space hNk) chi `<=` D)
    (z : subspace_space W) :
  graph_section_operator p j (graph_section_extension p j g chi z) = subspace_val z.
Proof.
have hfix := graph_section_operator_fixed hj ha z.
rewrite /graph_section_extension.
set Pz := p (subspace_val z).
have hlin : graph_section_operator p j
    (subspace_val z + chi Pz *: (g Pz - subspace_val z)) =
    graph_section_operator p j (subspace_val z) +
    chi Pz *: graph_section_operator p j (g Pz - subspace_val z).
  by rewrite linearD linearZ.
have hcorr : chi Pz *: graph_section_operator p j (g Pz - subspace_val z) = 0.
  case: (pselect (V Pz))=> [hv|hv].
  - rewrite /graph_section_operator hom_compE !hom_of_linearE linearB /=.
    by rewrite (hg _ hv) subrr linear0 scaler0.
  - have h0 : chi Pz = 0.
      apply: (@real_function_zero_off_support R (real_norm_metric_space hNk) chi Pz).
      by move=> hs; apply: hv; exact: hDV _ (hchiD _ hs).
    by rewrite h0 scale0r.
by rewrite hlin hfix hcorr addr0.
Qed.

(** Source for [graph_section_extension_outside]: Allard 2.8(4): if chi has
    support in D and p(z) is outside D, then F(z)=z, so the extension leaves
    the exterior unchanged. Supporting formula. *)
Lemma graph_section_extension_outside
    (g : Rk -> Rn) (chi : Rk -> R) (D : set Rk)
    (hchiD : @real_function_support R (real_norm_metric_space hNk) chi `<=` D)
    (z : subspace_space W) : ~ D (p (subspace_val z)) ->
  graph_section_extension p j g chi z = subspace_val z.
Proof.
move=> hn.
have hz : chi (p (subspace_val z)) = 0.
  apply: (@real_function_zero_off_support R (real_norm_metric_space hNk)
    chi (p (subspace_val z))).
  by move=> hs; apply: hn; exact: hchiD hs.
by rewrite /graph_section_extension hz scale0r addr0.
Qed.

(** Source for [graph_section_extension_plateau]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: if chi(p(z))=1 on V, then F(z)=g(p(z)). This is the
    local inverse-image comparison used for the cover of the graph patch. *)
Lemma graph_section_extension_plateau
    (g : Rk -> Rn) (chi : Rk -> R) (V : set Rk)
    (hg : forall u, V u -> p (g u) = u) z :
  V (p (subspace_val z)) -> chi (p (subspace_val z)) = 1 ->
  graph_section_extension p j g chi z = g (p (subspace_val z)).
Proof.
by move=> hV h1; rewrite /graph_section_extension h1 scale1r addrC subrK.
Qed.

End CorrectedMap.

(** Source for [is_admissible_graph_ball]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: c,r is admissible when r is positive and the closed
    doubled ball B(c,2r) is contained in the graph domain. The positive radius
    also gives a nonempty smaller covering ball. Definition. *)
Definition is_admissible_graph_ball (V : set Rk) (q : (Rk*R)%type) : Prop :=
  0 < q.2 /\ [set z | Nk (z-q.1) <= 2*q.2] `<=` V.

Local Notation graphBall V := (set_type (is_admissible_graph_ball V)).
Local Notation cball c r := ([set z : Rk | Nk (z-c) <= r]).
Local Notation oball c r := ([set z : Rk | Nk (z-c) < r]).
Local Notation graphOpenBall q := (oball q.1 q.2).

(** Source for [graph_ball_radius_exists]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: a positive radius whose doubled closed ball stays in
    an open subset of R^k. One third of a supplied neighbourhood radius
    suffices. Supporting lemma. *)
Lemma graph_ball_radius_exists (V : set Rk)
    (hV : forall a, V a -> norm_domain_interior Nk V a) a : V a ->
  exists r, 0 < r /\ cball a r `<=` V.
Proof.
move=> ha; have [d [hd hball]] := hV a ha.
exists (d/3); split; first by rewrite divr_gt0.
move=> x hx.
have hx' : Nk (x-a) <= d/3 := hx.
have hdx : Nk (x-a) < d.
  have h0 : 0 <= Nk (x-a) := inner_norm_nonnegative hBk (x-a).
  lra.
have <- : a + (x-a) = x by rewrite addrC subrK.
exact: hball (x-a) hdx.
Qed.

(** Source for [graph_admissible_ball_exists]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: every point of the graph domain is the centre of an
    admissible ball, and lies in the corresponding smaller open ball.
    Supporting fact for the Lindelof cover. *)
Lemma graph_admissible_ball_exists (V : set Rk)
    (hV : forall a, V a -> norm_domain_interior Nk V a) a : V a ->
  exists q : (Rk*R)%type, is_admissible_graph_ball V q /\ graphOpenBall q a.
Proof.
move=> ha; have [r [hr hsub]] := graph_ball_radius_exists hV ha.
have hq : is_admissible_graph_ball V (a, r/3).
  split; first by rewrite divr_gt0.
  move=> x hx.
  have hx' : Nk (x-a) <= 2*(r/3) := hx.
  have hdx : Nk (x-a) < r.
    have h0 : 0 <= Nk (x-a) := inner_norm_nonnegative hBk (x-a).
    lra.
  by apply: hsub; exact: ltW hdx.
exists (a, r/3); split=> //.
by rewrite /= subrr inner_norm0 divr_gt0.
Qed.

(** Source for [graph_smooth_cutoff_exists]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: for an admissible ball, smoothness of a cutoff on the
    open doubled ball and vanishing outside its closure. The smaller closed
    ball is compact, and [smooth_compact_cutoff_exists] gives a smooth cutoff
    equal to one on an open neighbourhood around it. Direct formalisation. *)
Theorem graph_smooth_cutoff_exists (V : set Rk) (q : graphBall V) :
  exists chi : Rk -> R,
    is_smooth_compact_cutoff hNk (oball (val q).1 (2*(val q).2)) (cball (val q).1 (val q).2) chi /\
    forall x, ~ cball (val q).1 (2*(val q).2) x -> chi x = 0.
Proof.
have [hr hdouble] := @set_valP _ _ q.
have hU x (hx : oball (val q).1 (2*(val q).2) x) : norm_domain_interior Nk (oball (val q).1 (2*(val q).2)) x.
  exact: (@norm_open_ball_domain_interior R Rk Nk hNk (val q).1 (2*(val q).2) x hx).
have hKU : cball (val q).1 (val q).2 `<=` oball (val q).1 (2*(val q).2).
  move=> x hx.
  have hx' : Nk (x-(val q).1) <= (val q).2 := hx.
  have h0 : 0 <= Nk (x-(val q).1) := inner_norm_nonnegative hBk (x-(val q).1).
  rewrite /=; lra.
have hKc : @compact (real_norm_metric_space hNk) (cball (val q).1 (val q).2).
  exact: (@finite_norm_closed_ball_compact R Rk k (@coordinate_basis R k)
    (@coordinate_basisP R k) Nk hNk (val q).1 (val q).2).
pose K' := @Build_smooth_compact_set R Rk Nk hNk (oball (val q).1 (2*(val q).2))
  (cball (val q).1 (val q).2) hKU hKc.
have [chi hchi] := smooth_compact_cutoff_exists hbk K' hU.
exists chi; split; first exact: hchi.
move=> x hn.
have hsd : @real_function_support R (real_norm_metric_space hNk) chi `<=`
  cball (val q).1 (2*(val q).2).
  apply: subset_trans (smooth_cutoff_support_in_domain hchi) _.
  by move=> y hy; exact: ltW hy.
apply: (@real_function_zero_off_support R (real_norm_metric_space hNk) chi x).
by move=> hs; apply: hn; exact: hsd hs.
Qed.

(** Source for [graph_selected_cutoff]: Allard 2.8(4): smooth cutoff chosen
    separately for each admissible pair. Definition using the proved existence
    theorem rather than a new private construction. *)
Definition graph_selected_cutoff (V : set Rk) (q : graphBall V) : Rk -> R :=
  projT1 (cid (graph_smooth_cutoff_exists q)).

(** Source for [graph_selected_cutoff_spec]: Allard 2.8(4): the selected
    admissible-ball cutoff satisfies smoothness, compact support and the
    vanishing law outside the doubled ball. Supporting lemma. *)
Lemma graph_selected_cutoff_spec (V : set Rk) (q : graphBall V) :
  is_smooth_compact_cutoff hNk (oball (val q).1 (2*(val q).2)) (cball (val q).1 (val q).2)
    (graph_selected_cutoff q) /\
  forall x, ~ cball (val q).1 (2*(val q).2) x -> graph_selected_cutoff q x = 0.
Proof. exact: (projT2 (cid (graph_smooth_cutoff_exists q))). Qed.

(** Source for [graph_selected_section]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: the total cutoff section associated to an
    admissible ball, with its selected cutoff. Definition. *)
Definition graph_selected_section
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p)
    (g : Rk -> Rn) (V : set Rk) (q : graphBall V) :=
  graph_section_extension p j g (graph_selected_cutoff q).

(** Source for [graph_selected_section_laws]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: each admissible-ball extension is globally class one
    on the restricted domain and satisfies T(F(z))=z there. Direct
    formalisation using the selected cutoff laws. *)
Theorem graph_selected_section_laws
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p)
    (g : Rk -> Rn) (V : set Rk) (q : graphBall V)
    (hg : norm_class hNk (inner_norm_real_norm hBn) V g 1)
    (hg' : forall u, V u -> p (g u) = u) :
  norm_class_one (inner_norm
    (@restricted_inner_productP R Rn (@euclidean_inner_product R n) hBn
      (graph_section_image p j)))
    (inner_norm hBn) setT (graph_selected_section hj ha g q) /\
  forall z, (set_val (graph_section_plane hj ha) : Hom Rn Rn)
    (graph_selected_section hj ha g q z) = subspace_val z.
Proof.
have [hchi hz] := graph_selected_cutoff_spec q.
have hq := @set_valP _ _ q.
have hsupD : @real_function_support R (real_norm_metric_space hNk)
  (graph_selected_cutoff q) `<=` cball (val q).1 (2*(val q).2).
  apply: subset_trans (smooth_cutoff_support_in_domain hchi) _.
  by move=> y hy; exact: ltW hy.
have hDc : @closed (real_norm_metric_space hNk) (cball (val q).1 (2*(val q).2)).
  have hc : @compact (real_norm_metric_space hNk) (cball (val q).1 (2*(val q).2)) :=
    @finite_norm_closed_ball_compact R Rk k (@coordinate_basis R k)
      (@coordinate_basisP R k) Nk hNk (val q).1 (2*(val q).2).
  exact: compact_closed (@metric_hausdorff R (real_norm_metric_space hNk)) hc.
split.
- exact: (graph_section_extension_class_one hj ha hDc hg
    (smooth_cutoff_class hchi 1%N) hq.2 hsupD).
- move=> z; exact: (graph_section_extension_identity hj ha hg' hq.2 hsupD z).
Qed.

(** Source for [graph_selected_section_on_small_ball]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: on the small open ball with centre c and radius r,
    the selected section evaluated at j(u) equals g(u). The compact cutoff has
    an open plateau containing the smaller closed ball. Direct formalisation. *)
Lemma graph_selected_section_on_small_ball
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn})
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p)
    (g : Rk -> Rn) (V : set Rk) (q : graphBall V)
    (hg : forall u, V u -> p (g u) = u) u : graphOpenBall (val q) u ->
  graph_selected_section hj ha g q (subspace_lift (graph_section_operator_memberJ hj ha u)) = g u.
Proof.
move=> hu.
have [hchi hz] := graph_selected_cutoff_spec q.
have hq := @set_valP _ _ q.
have hu' : Nk (u - (val q).1) < (val q).2 := hu.
have hr : 0 < (val q).2 := hq.1.
have hsmall : cball (val q).1 (val q).2 u by rewrite /=; exact: ltW hu'.
have hdom : V u by apply: hq.2; rewrite /=; lra.
have [W [hWo [hKW hWone]]] := smooth_cutoff_neighbourhood_plateau hchi.
have hWU : W u.
  apply: (hKW _ hsmall).
have h1 : graph_selected_cutoff q u = 1 by exact: hWone u hWU.
rewrite /graph_selected_section.
have he : p (subspace_val (subspace_lift (graph_section_operator_memberJ hj ha u))) = u.
  by rewrite subspace_liftE graph_projection_j_left_inverse //.
have hpV : V (p (subspace_val (subspace_lift (graph_section_operator_memberJ hj ha u)))).
  by rewrite he; exact: hdom.
have hp1 : graph_selected_cutoff q
  (p (subspace_val (subspace_lift (graph_section_operator_memberJ hj ha u)))) = 1.
  by rewrite he; exact: h1.
have hval := graph_section_extension_plateau hg hpV hp1.
by rewrite he in hval.
Qed.

(** Source for [countable_graph_ball_cover]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: a countable family of admissible balls whose smaller
    open balls cover an open graph domain. The proof forms all admissible double
    balls and applies the Lindelof countable-open-subcover theorem. Direct
    formalisation. *)
Theorem countable_graph_ball_cover (V : set Rk)
    (hg : forall a, V a -> norm_domain_interior Nk V a) :
  exists C : set (graphBall V), countable C /\
    forall a, V a -> exists q, C q /\ graphOpenBall (val q) a.
Proof.
pose P : set (set Rk) := [set B | exists q : graphBall V, B = graphOpenBall (val q)].
have hPopen B : P B -> @open (inner_metric_space hBk) B.
  move=> [q ->]; rewrite openE=> x hx.
  have hi : norm_domain_interior Nk (graphOpenBall (val q)) x.
    exact: (@norm_open_ball_domain_interior R Rk Nk hNk (val q).1 (val q).2 x hx).
  apply/(@inner_real_norm_same_nbhs R Rk _ hBk x _).2.
  exact: (norm_domain_interior_neighbourhood hNk _ x).1 hi.
have hcover : V `<=` \bigcup_(B in P) B.
  move=> a ha; have [qp [hq hcentre]] := graph_admissible_ball_exists hg ha.
  by exists (graphOpenBall qp)=> //; exists (SigSub (mem_set hq)).
have [base hbase] := @euclidean_countable_open_base R k.
have [G [hGP [hGc hGcover]]] := countable_base_open_subcover hbase hPopen hcover.
case: (pselect (exists a, V a))=> [[a0 ha0]|hVe]; last first.
  exists set0; split; first exact: countable0.
  by move=> a ha; exfalso; apply: hVe; exists a.
have [qp0 [hq0 _]] := graph_admissible_ball_exists hg ha0.
have hex B : exists q : graphBall V, G B -> B = graphOpenBall (val q).
  case: (pselect (G B))=> [hb|hb].
  - by have [q hq] := hGP B hb; exists q.
  - by exists (SigSub (mem_set hq0)).
pose q B := projT1 (cid (hex B)).
have hq B : G B -> B = graphOpenBall (val (q B)) := projT2 (cid (hex B)).
exists (q @` G); split.
- exact: sub_countable (card_image_le _ _) hGc.
- move=> a ha; have [B hB hxB] := hGcover a ha.
  exists (q B); split; first by exists B.
  by rewrite -(hq B hB).
Qed.

(** Source for [class_one_section_family]: Allard 2.8(4); blueprint
    new:rectifiable_equiv: for a local orthogonal graph chart with class-one
    inverse, a countable family of total class-one sections has every local
    small-ball image in the graph data. Their projections are genuine members
    of G(n,k), their restricted class-one domains are preserved, and their
    graph images cover B intersect T. Direct formalisation. *)
Theorem class_one_section_family (B T : set Rn)
    (p : {linear Rn -> Rk}) (j : {linear Rk -> Rn}) (g : Rk -> Rn)
    (hj : is_orthogonal_map (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j)
    (ha : is_adjoint (@euclidean_inner_product R k)
      (@euclidean_inner_product R n) j p)
    (hg : norm_class hNk (inner_norm_real_norm hBn) (p @` T) g 1)
    (hVeq : p @` (B `&` T) = p @` T)
    (hg' : forall u, (p @` T) u -> p (g u) = u)
    (hginv : forall x, B x -> T x -> g (p x) = x) :
  exists C : set (graphBall (p @` T)), countable C /\
    (forall q : graphBall (p @` T),
      norm_class_one (inner_norm
        (@restricted_inner_productP R Rn (@euclidean_inner_product R n) hBn
          (graph_section_image p j)))
        (inner_norm hBn) setT (graph_selected_section hj ha g q) /\
      forall z, (set_val (graph_section_plane hj ha) : Hom Rn Rn)
        (graph_selected_section hj ha g q z) = subspace_val z) /\
    (forall u, (p @` T) u -> exists q, C q /\ graphOpenBall (val q) u) /\
    (forall x, B x -> T x -> exists q, C q /\ exists z,
      graph_selected_section hj ha g q z = x).
Proof.
have hg0 := norm_class_continuous hg.
have hgOpen a (ha' : (p @` T) a) : norm_domain_interior Nk (p @` T) a.
  by have [hi _] := hg0 a ha'.
have [C [hCc hCcover]] := countable_graph_ball_cover hgOpen.
exists C; split=> //; split.
  by move=> q; exact: (graph_selected_section_laws hj ha q hg hg').
split; first exact: hCcover.
move=> x hxB hxT.
have [q [hCq hq]] : exists q, C q /\ graphOpenBall (val q) (p x).
  by apply: hCcover; exists x.
exists q; split=> //.
exists (subspace_lift (graph_section_operator_memberJ hj ha (p x))).
by rewrite (graph_selected_section_on_small_ball hj ha hg' hq) hginv.
Qed.
End SectionExtension.
