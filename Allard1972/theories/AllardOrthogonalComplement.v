(** Allard (1972), the final assertion of 2.3, printed p. 422; blueprint
    label al:2.3. Allard states S^perp = {x : x • y = 0 for every y ∈ S},
    with S^perp ∈ G(n,n-k). Under the identification of S with the orthogonal
    projector onto S made in 2.3, p. 421, the complementary projector is
    1_{R^n} - S, and the image assertion follows from the same formula.
    Allard's 2.1 makes k <= n a standing convention. We retain it as an
    explicit hypothesis of [allard_2_3_perp], where it also justifies the
    coercion n%:R - k%:R = (n-k)%:R. The supporting development applies to an
    arbitrary finite dimensional inner product space, as in
    AllardOrthogonalProjectors.v. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import InnerProductUP InnerProductLaws Bilinear TensorUP Hom
  LinearBasis AdjointUP AdjointLaws Adjoint OrthonormalFamilies
  OrthonormalProjection GrassmannAbbreviations GrassmannHomogeneousSpace OrthogonalComplement
  SubspaceEquality EuclideanInnerProduct FiniteCoordinates TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Complement.
Variable R : realType.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable n : nat.
Variable b : 'I_n -> V.
Hypothesis hb : is_basis b.
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _) b hb).
Local Notation ident := (hom_of_linear (linear_id V)).

(** Source for [orthogonal_projector_perp]: Allard 2.3, p. 422: S^perp =
    1_{R^n} - S for an orthogonal projector S. We use the same formula in an
    arbitrary finite dimensional inner product space. Definition. *)
Definition orthogonal_projector_perp (S : Hom V V) : Hom V V := ident - S.

(** Source for [orthogonal_projector_perpE]: Allard 2.3, p. 422:
    S^perp(x) = x - S(x). Supporting formula. *)
Lemma orthogonal_projector_perpE (S : Hom V V) x :
  orthogonal_projector_perp S x = x - S x.
Proof. by rewrite /orthogonal_projector_perp hom_addE. Qed.

(** Source for [orthogonal_projector_perp_decomposition]: Allard 2.3, p. 422:
    the decomposition x = S(x) + S^perp(x). Supporting formula. *)
Lemma orthogonal_projector_perp_decomposition (S : Hom V V) x :
  x = S x + orthogonal_projector_perp S x.
Proof. by rewrite orthogonal_projector_perpE addrC subrK. Qed.

Section Projector.
Variable k : nat.
Variable S : Hom V V.
Hypothesis hS : is_orthogonal_projector hB hb k S.

(** Source for [orthogonal_projector_perp_annihilates]: Allard 2.3, p. 422:
    the image of S^perp is orthogonal to im S, hence S(S^perp(x)) = 0.
    Supporting formula. *)
Lemma orthogonal_projector_perp_annihilates x : S (orthogonal_projector_perp S x) = 0.
Proof.
by rewrite orthogonal_projector_perpE linearB /= (orthogonal_projector_idempotent hS) subrr.
Qed.

(** Source for [orthogonal_projector_perp_on_image]: Allard 2.3, p. 422:
    S^perp vanishes on im S. Supporting formula. *)
Lemma orthogonal_projector_perp_on_image x : orthogonal_projector_perp S (S x) = 0.
Proof. by rewrite orthogonal_projector_perpE (orthogonal_projector_idempotent hS) subrr. Qed.

(** Source for [orthogonal_projector_perp_idempotent]: Allard 2.3, p. 422:
    S^perp is a projector, S^perp(S^perp(x)) = S^perp(x). Supporting formula. *)
Lemma orthogonal_projector_perp_idempotent x :
  orthogonal_projector_perp S (orthogonal_projector_perp S x) = orthogonal_projector_perp S x.
Proof.
by rewrite [in LHS]orthogonal_projector_perpE orthogonal_projector_perp_annihilates subr0.
Qed.

(** Source for [orthogonal_projector_perp_symmetric]: Allard 2.3, p. 422:
    S^perp(x) • y = x • S^perp(y), since this holds for S. Supporting
    formula. *)
Lemma orthogonal_projector_perp_symmetric x y :
  B (orthogonal_projector_perp S x) y = B x (orthogonal_projector_perp S y).
Proof.
rewrite !orthogonal_projector_perpE (bilBl (inner_bilinear hB)) (bilBr (inner_bilinear hB)).
by rewrite (orthogonal_projector_symmetric hS).
Qed.

(** Source for [orthogonal_projector_perp_orthogonal]: Allard 2.3, p. 422:
    S(x) • S^perp(y) = 0. Supporting formula. *)
Lemma orthogonal_projector_perp_orthogonal x y : B (S x) (orthogonal_projector_perp S y) = 0.
Proof.
by rewrite (orthogonal_projector_symmetric hS) orthogonal_projector_perp_annihilates
  (bil0r (inner_bilinear hB)).
Qed.

(** Source for [orthogonal_projector_perp_composition]: Allard 2.3, p. 422:
    S ∘ S^perp = S^perp ∘ S = 0. Supporting formulas. *)
Theorem orthogonal_projector_perp_composition :
  hom_comp S (orthogonal_projector_perp S) = 0 /\
  hom_comp (orthogonal_projector_perp S) S = 0.
Proof.
split; apply: hom_ext=> x; rewrite hom_compE hom_zeroE.
- exact: orthogonal_projector_perp_annihilates.
- exact: orthogonal_projector_perp_on_image.
Qed.
End Projector.

(** Source for [trace_orthonormal_identity]: Federer 1.4.5, p. 21, and 1.7.1,
    p. 28: the trace of the identity on an n dimensional inner product space
    is n. Supporting lemma. *)
Lemma trace_orthonormal_identity : tr ident = n%:R.
Proof.
have [e [he ho]] := orthonormal_basis_exists_finite hB hb.
rewrite (trace_orthonormal hB hb he ho).
under eq_bigr do rewrite hom_of_linearE /= ho eqxx.
by rewrite sumr_const card_ord.
Qed.

(** Source for [orthogonal_projector_perp_is_orthogonal_projector]: Allard 2.3,
    p. 422: if S is an orthogonal projector of rank k, then S^perp = 1 - S
    is an orthogonal projector of rank n-k. The explicit k <= n hypothesis is
    needed for the natural subtraction in the rank and is automatic for the
    Grassmann manifold in Allard's intended setting. Direct formalisation. *)
Theorem orthogonal_projector_perp_is_orthogonal_projector (k : nat) (S : Hom V V) :
  (k <= n)%N -> is_orthogonal_projector hB hb k S ->
  is_orthogonal_projector hB hb (n-k) (orthogonal_projector_perp S).
Proof.
move=> hkn hS; split.
- apply: hom_ext=> x; rewrite hom_compE.
  exact: orthogonal_projector_perp_idempotent hS x.
- apply: symmetric_adjoint.
  exact: orthogonal_projector_perp_symmetric hS.
- rewrite /orthogonal_projector_perp linearB trace_orthonormal_identity.
  have [_ _ htr] := hS.
  by rewrite htr natrB.
Qed.

(** Source for [orthogonal_projector_perp_image]: Allard 2.3, p. 422:
    im S^perp = R^n ∩ {x : x • y = 0 for y ∈ im S}. In the project's
    vocabulary the right-hand side is the orthogonal complement of the image
    subspace, Federer 1.7.3, p. 29. Direct formalisation. *)
Theorem orthogonal_projector_perp_image k (S : Hom V V) :
  is_orthogonal_projector hB hb k S ->
  linear_image_subspace (hom_as_linear (orthogonal_projector_perp S)) =
  orthogonal_complement hB (linear_image_subspace (hom_as_linear S)).
Proof.
move=> hS; apply: subspace_ext=> y; split.
- move=> [x <-] z [w <-].
  change (B (orthogonal_projector_perp S x) (S w) = 0).
  rewrite (inner_symmetric hB).
  exact: orthogonal_projector_perp_orthogonal hS w x.
- move=> hy.
  have hy0 : B (S y) (S y) = 0.
    rewrite (allard_2_3_1 hS) (orthogonal_projector_symmetric hS).
    exact: (hy (S y) (ex_intro _ y (erefl _))).
  have hSy : S y = 0.
    apply/eqP; rewrite -(inner_self_eq0 hB).
    apply/eqP.
    exact: hy0.
  exists y.
  change (orthogonal_projector_perp S y = y).
  by rewrite orthogonal_projector_perpE hSy subr0.
Qed.
End Complement.

Section Euclidean.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).

(** Source for [allard_2_3_perp]: Allard 2.3, p. 422: if S ∈ G(n,k), then
    S^perp = 1_{R^n} - S ∈ G(n,n-k). As in Allard, membership in G(n,k)
    requires k <= n; this hypothesis is explicit here and also justifies the
    trace computation (n-k)%:R = n%:R - k%:R. Direct formalisation. *)
Theorem allard_2_3_perp (S : Hom Rn Rn) :
  (k <= n)%N -> orthogonal_projectors R n k S ->
  orthogonal_projectors R n (n-k) (orthogonal_projector_perp S).
Proof. exact: orthogonal_projector_perp_is_orthogonal_projector. Qed.

(** Source for [allard_2_3_perp_image]: Allard 2.3, p. 422: the image of
    S^perp is R^n ∩ {x : x • y = 0 for y ∈ im S}, the orthogonal complement
    of im S. Direct formalisation. *)
Theorem allard_2_3_perp_image (S : Hom Rn Rn) :
  orthogonal_projectors R n k S ->
  linear_image_subspace (hom_as_linear (orthogonal_projector_perp S)) =
  orthogonal_complement hBn (linear_image_subspace (hom_as_linear S)).
Proof. exact: orthogonal_projector_perp_image. Qed.
End Euclidean.
