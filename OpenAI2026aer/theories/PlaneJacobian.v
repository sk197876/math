(** OpenAI (2026), Lemma 2.3(1), blueprint lt:jacobian.
    The Jacobian of the projection of one plane onto another. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.
From Federer Require Import LinearBasis FiniteSpans OrthonormalCapacityExtension
  OrthogonalInjectionSpaces BasisEigenvalueDeterminant EuclideanLinearMaps ExteriorDeterminant.

From Federer Require Import EuclideanLinearJacobian EuclideanOrthonormalJacobian
  OrthogonalMaps OrthonormalFrameMap TangentIsometryPartialJacobian
  ExteriorOperatorNorm TopMiddleJacobianComposition HomCompositionDeterminant.
From Allard Require Import AllardJacobians.
From MK2 Require Import HeightShapeEigenbasis.
From OpenAI2026aer Require Import TiltDeterminant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneJacobian.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Local Notation detL F := (@euclidean_det R n (hom_as_linear F)).
Local Notation J := (euclidean_linear_jacobian m).
Variable S : G.
Local Notation hs := (projection_grassmannP S).

(** Source for [aer_jacobian_left_factor]: blueprint lt:jacobian,
    item:lt:jac:formula, by Federer (1969), 1.7.6, pp. 33–34.
    Factor the exterior power through the top exterior power of S. *)
Lemma aer_jacobian_left_factor (L M : H) :
  (forall x, P S (M x) = M x) ->
  J (hom_comp L M) = J (hom_comp L (P S)) * J M.
Proof.
move=> fixed.
have [u [orth frame]] := projection_grassmann_frame S.
have [j [hj hju]] := orthonormal_frame_map_exists hB orth.
pose D := hom_of_linear j.
pose Q := hom_of_linear (inner_adjoint (@euclidean_inner_productP R m) hB
  (@coordinate_basisP R m) j).
pose K := hom_comp Q M.
have fac : hom_comp D K = M.
  apply: hom_ext=> x; rewrite hom_compE /K hom_compE /D /Q !hom_of_linearE.
  by rewrite -(frame_projector_factor hju) -frame fixed.
have fac' : hom_comp L M = hom_comp (hom_comp L D) K.
  by apply: hom_ext=> x; rewrite !hom_compE -[D (K x)](hom_compE D K x) fac.
have jd : J D = 1 by apply: euclidean_orthogonal_top_jacobian_one; exact: hj.
have same := euclidean_top_middle_jacobian_compose K D.
rewrite fac jd mul1r in same.
by rewrite frame (jacobian_frame_projector_factor L hj hju) fac'
  euclidean_top_middle_jacobian_compose same.
Qed.

(** Source for [aer_plane_jacobian_orthogonal_images]: blueprint
    lt:jacobian, item:lt:jac:formula. The images of the frame vectors
    may include zero. *)
Lemma aer_plane_jacobian_orthogonal_images (L : H) (u : 'I_m -> V) :
  orthonormal_family B u -> P S = frame_projector hB u ->
  (forall i j, i != j -> B (L (u i)) (L (u j)) = 0) ->
  J (hom_comp L (P S)) = \prod_i N (L (u i)).
Proof.
move=> orth frame images.
have [j [hj hju]] := orthonormal_frame_map_exists hB orth.
rewrite frame (jacobian_frame_projector_factor L hj hju).
rewrite (euclidean_jacobian_orthogonal_frame_images (@coordinate_basis_orthonormal R m)).
- by apply: eq_bigr=> i _; rewrite hom_compE hom_of_linearE hju.
by move=> i l ne; rewrite !hom_compE !hom_of_linearE !hju images.
Qed.
(** Source for [aer_jacobian_transpose]: blueprint lt:jacobian,
    item:lt:jac:formula. The two maps are adjoints. *)
Lemma aer_jacobian_transpose (T : G) :
  J (hom_comp (P S) (P T)) = J (hom_comp (P T) (P S)).
Proof.
apply: (@exterior_operator_adjoint_norm_equal R (euclidean_two_nonzero R)
  V V B B hB hB n n (@coordinate_basis R n) (@coordinate_basis R n)
  basis basis (hom_as_linear (hom_comp (P S) (P T)))
  (hom_as_linear (hom_comp (P T) (P S))) _ m).
move=> x y; change (B x (hom_comp (P T) (P S) y) = B (hom_comp (P S) (P T) x) y).
by rewrite !hom_compE (orthogonal_projector_symmetric hs)
  (orthogonal_projector_symmetric (projection_grassmannP T)).
Qed.

(** Source for [aer_projection_jacobian]: blueprint lt:jacobian,
    item:lt:jac:formula. Compute the square before taking the
    nonnegative square root. *)
Theorem aer_projection_jacobian (T : G) :
  (m <= n)%N ->
  J (hom_comp (P S) (P T)) = Num.sqrt (detL (Id-aer_tilt_operator S T)).
Proof.
move=> mn.
have [u [b [orth frame proj eig bounds]]] := aer_tilt_eigenframe S T.
have fixed x : aer_tilt_operator S T (P S x) = aer_tilt_operator S T x.
  by rewrite /aer_tilt_operator !hom_compE (orthogonal_projector_idempotent hs).
have pair i j : B (P T (u i)) (P T (u j)) = (1-b i) * B (u i) (u j).
  have h := aer_tilt_pairing S T (u i) (u j).
  rewrite !proj aer_tilt_formE eig (inner_scalel hB) in h.
  rewrite (allard_2_3_1 (projection_grassmannP T)) mulrBl mul1r h.
  by rewrite subKr.
have images i j : i != j -> B (P T (u i)) (P T (u j)) = 0.
  by move=> ne; rewrite pair orth (negbTE ne) mulr0.
have sq : J (hom_comp (P T) (P S)) ^+ 2 = detL (Id-aer_tilt_operator S T).
  rewrite (aer_plane_jacobian_orthogonal_images orth frame images)
    (aer_horizontal_determinant mn orth frame fixed eig).
  rewrite expr2 -big_split; apply: eq_bigr=> i _ /=.
  by rewrite -expr2 inner_norm_sqr pair orth eqxx /= mulr1.
by rewrite aer_jacobian_transpose -sq sqrtr_sqr ger0_norm ?euclidean_linear_jacobian_nonnegative.
Qed.
(** Source for [aer_jacobian_plane_one]: blueprint lt:jacobian,
    item:lt:jac:formula. A unit exterior product spans the top
    exterior power of S. *)
Lemma aer_jacobian_plane_one : J (P S) = 1.
Proof.
have [u [orth frame]] := projection_grassmann_frame S.
have same : hom_comp Id (P S) = P S by apply: hom_ext=> x; rewrite hom_compE hom_of_linearE.
have images i j : i != j -> B (Id (u i)) (Id (u j)) = 0.
  by move=> ne; rewrite !hom_of_linearE; change (B (u i) (u j) = 0); rewrite orth (negbTE ne).
rewrite -same (aer_plane_jacobian_orthogonal_images orth frame images).
apply: big1=> i _; change (N (u i) = 1).
by apply: inner_norm_value; rewrite ?ler01 // orth eqxx expr1n.
Qed.

Hypothesis mn : (m <= n)%N.
Variable A : H.
Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y)).

(** Source for [aer_horizontal_jacobian]: blueprint lt:jacobian,
    item:lt:jac:formula. The factors on the orthogonal complement
    of S are one. *)
Lemma aer_horizontal_jacobian :
  J (hom_comp (Id-A) (P S)) = `|detL (Id-A)|.
Proof.
have [u [a [orth [frame eig]]]] := @mk2_height_shape_tangent_eigenbasis R n m
  (P S) A hs horizontal sym.
have diag i : (Id-A) (u i) = (1-a i) *: u i.
  by rewrite (linB (hom_eval_linear _)) hom_of_linearE eig scalerBl scale1r.
have images i j : i != j -> B ((Id-A) (u i)) ((Id-A) (u j)) = 0.
  by move=> ne; rewrite !diag (inner_scalel hB) (inner_scaler hB)
    orth (negbTE ne) !mulr0.
rewrite (aer_plane_jacobian_orthogonal_images orth frame images)
  (aer_horizontal_determinant mn orth frame fixed eig) normr_prod.
apply: eq_bigr=> i _; rewrite diag inner_normZ.
have nu : N (u i) = 1 by apply: inner_norm_value; rewrite ?ler01 // orth eqxx expr1n.
by rewrite nu mulr1.
Qed.

(** Source for [aer_nearest_jacobian]: blueprint lt:jacobian,
    item:lt:jac:formula. Substitute the derivative of the nearest
    point projection from lt:new-nearest. *)
Theorem aer_nearest_jacobian (L : H) (T : G) :
  (forall x, L ((Id-A) x) = x) -> 0 < detL (Id-A) ->
  J (hom_comp (hom_comp L (P S)) (P T)) =
    Num.sqrt (detL (Id-aer_tilt_operator S T)) / detL (Id-A).
Proof.
move=> inv det0.
pose M := hom_comp (Id-A) (P S).
have toS x : P S (M x) = M x.
  rewrite /M hom_compE (linB (hom_eval_linear _)) hom_of_linearE.
  change (P S (P S x - A (P S x)) = P S x - A (P S x)).
  by rewrite (linB (hom_linear (P S))) (orthogonal_projector_idempotent hs) horizontal.
have ident : hom_comp L M = P S by apply: hom_ext=> x; rewrite /M !hom_compE inv.
have fac := aer_jacobian_left_factor L toS.
rewrite ident aer_jacobian_plane_one /M aer_horizontal_jacobian (gtr0_norm det0) in fac.
have adj : hom_comp (hom_comp L (P S)) (P T) = hom_comp L (hom_comp (P S) (P T)).
  by apply: hom_ext=> x; rewrite !hom_compE.
have onto x : P S (hom_comp (P S) (P T) x) = hom_comp (P S) (P T) x.
  by rewrite hom_compE (orthogonal_projector_idempotent hs).
rewrite adj (aer_jacobian_left_factor L onto) (aer_projection_jacobian T mn).
apply: (mulIf (lt0r_neq0 det0)).
by rewrite divfK ?(lt0r_neq0 det0) // mulrAC -fac mul1r.
Qed.
End PlaneJacobian.
