(** Allard (1972), 2.4, printed p. 422; blueprint label al:2.4. The map
    exterior_k(f o S) has rank at most one. This module makes its rank-one
    coefficient and image explicit, proves equality of its operator and
    Hilbert--Schmidt norms, and derives the square root of the determinant of
    the adjoint-composite of the restriction to im S. All statements include
    degree zero. The previously proved operator-norm Jacobian and Gram facts
    in AllardJacobians.v are used without alteration. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra ring classical_sets functions topology.
From Federer Require Import InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities InnerNormalization
  LinearBasis Bilinear ModuleQuotient SubspaceCarrier SubspaceSums TensorUP Hom HomInner HomInnerCoordinates OperatorNormUP OperatorNormLaws
  AdjointUP Adjoint OrthonormalFamilies OrthonormalFrameMap GrassmannAbbreviations MetricSubsetBackground
  EuclideanInnerProduct EuclideanLinearMaps FiniteCoordinates ExteriorGrading ExteriorMaps ExteriorMapScaling
  ExteriorBases ExteriorDeterminant ExteriorOperatorEstimate EuclideanLinearJacobian ExteriorFrameUnitNorm
  InnerExterior InnerExteriorBasis InnerExteriorPositivity
  ExteriorNorm ExteriorOperatorNorm
  ExteriorHomInner TopExteriorHomEvaluation TopHomDeterminant FiniteExteriorPowers
  FiniteOrdinalBasis SpanningDimensionBound LinearRankUP.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann
  AllardJacobians.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RankOneMaps.
Variable R : realType.
Variables V W : lmodType R.
Variables B : V -> V -> R.
Variables C : W -> W -> R.
Hypothesis hB : is_inner_product B.
Hypothesis hC : is_inner_product C.
Variable n : nat.
Variable b : 'I_n -> V.
Hypothesis hb : is_basis b.
Hypothesis ho : orthonormal_family B b.

(** Source for [rank_one_coefficient_vector]: Allard 2.4, pp. 422, proof:
    exterior_k(f o S) has the form omega . eta. The coefficient functional is
    represented by its coordinates on the chosen orthonormal basis, without
    identifying V with its dual. Definition. *)
Definition rank_one_coefficient_vector (omega : Hom V R^o) : V :=
  \sum_i (omega (b i) : R) *: b i.

(** Source for [rank_one_coefficient_evaluate]: Allard 2.4, p. 422, proof:
    omega(x) = x . q, where q is the vector of coefficients of omega. This
    uses a named inner-product pairing rather than an identification of a
    vector with a covector. Supporting lemma. *)
Lemma rank_one_coefficient_evaluate (omega : Hom V R^o) x :
  B x (rank_one_coefficient_vector omega) = omega x.
Proof.
rewrite /rank_one_coefficient_vector (inner_sumr hB).
rewrite {2}(orthonormal_expansion hB hb ho x) linear_sum.
apply: eq_bigr=> i _; rewrite (inner_scaler hB) linearZ.
by rewrite mulrC.
Qed.

(** Source for [rank_one_coefficient_norm_sqr]: Allard 2.4, p. 422, proof:
    the squared length of the coefficient vector is the sum of its squared
    orthonormal coordinates, including the empty basis convention.
    Supporting lemma. *)
Lemma rank_one_coefficient_norm_sqr (omega : Hom V R^o) :
  inner_norm hB (rank_one_coefficient_vector omega) ^+ 2 =
    \sum_i (omega (b i) : R) ^+ 2.
Proof.
rewrite inner_norm_sqr rank_one_coefficient_evaluate.
rewrite /rank_one_coefficient_vector linear_sum.
apply: eq_bigr=> i _; rewrite linearZ.
change ((omega (b i) : R) * (omega (b i) : R) = (omega (b i) : R) ^+ 2).
by rewrite -expr2.
Qed.

(** Source for [rank_one_map_normalized_value]: Allard 2.4, p. 422, proof:
    at the normalised coefficient vector, omega . eta evaluated is the
    coefficient norm times eta. The hypothesis is exactly nonvanishing of the
    coefficient vector; degree zero is not separately treated. Supporting
    lemma. *)
Lemma rank_one_map_normalized_value (omega : Hom V R^o) (y : W) :
  rank_one_coefficient_vector omega != 0 ->
  rank_one_map omega y (inner_normalize hB (rank_one_coefficient_vector omega)) =
    inner_norm hB (rank_one_coefficient_vector omega) *: y.
Proof.
move=> hq; rewrite rank_one_mapE -rank_one_coefficient_evaluate.
congr (_ *: y).
pose q := rank_one_coefficient_vector omega.
rewrite /inner_normalize (inner_scalel hB) -(inner_norm_sqr hB q).
change ((inner_norm hB q)^-1 * (inner_norm hB q)^+2 = inner_norm hB q).
by rewrite expr2 mulrA mulVf ?mul1r // inner_norm_eq0.
Qed.

(** Source for [rank_one_map_zero_of_coefficient_zero]: Allard 2.4, p. 422,
    proof: omega . eta is zero when its coefficient functional is zero.
    This separate algebraic case covers zero-dimensional source spaces.
    Supporting lemma. *)
Lemma rank_one_map_zero_of_coefficient_zero (omega : Hom V R^o) (y : W) :
  rank_one_coefficient_vector omega = 0 -> forall x, rank_one_map omega y x = 0.
Proof.
move=> hq x; rewrite rank_one_mapE -rank_one_coefficient_evaluate hq.
by rewrite (bil0r (inner_bilinear hB)) scale0r.
Qed.

(** Source for [rank_one_map_operator_norm]: Allard 2.4, p. 422, proof: the
    operator norm of omega . eta is the product of the coefficient and image
    norms. Cauchy's inequality bounds every unit input and the normalised
    coefficient vector attains the bound. Supporting lemma. *)
Lemma rank_one_map_operator_norm (omega : Hom V R^o) (y : W) (L : R) :
  is_operator_norm hB hC (hom_as_linear (rank_one_map omega y)) L ->
  L = inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y.
Proof.
move=> hL; case: (eqVneq (rank_one_coefficient_vector omega) 0)=> hq.
- rewrite ((operator_norm_zero_iff hL).2
    (rank_one_map_zero_of_coefficient_zero y hq)) hq inner_norm0 mul0r.
  by [].
- apply: (operator_norm_unique hL _); constructor.
  + move=> x hx.
  change (inner_norm hC (rank_one_map omega y x) <=
    inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y).
  rewrite rank_one_mapE inner_normZ -rank_one_coefficient_evaluate.
  have h1 : `|B x (rank_one_coefficient_vector omega)| * inner_norm hC y <=
      (inner_norm hB x * inner_norm hB (rank_one_coefficient_vector omega)) *
        inner_norm hC y :=
    ler_wpM2r (inner_norm_nonnegative hC y)
      (inner_cauchy hB x (rank_one_coefficient_vector omega)).
  have h2 : (inner_norm hB x * inner_norm hB (rank_one_coefficient_vector omega)) *
      inner_norm hC y <=
      inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y.
    have hnq := inner_norm_nonnegative hB (rank_one_coefficient_vector omega).
    have hny := inner_norm_nonnegative hC y.
    have hqy : 0 <= inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y :=
      mulr_ge0 hnq hny.
    have hxm : 0 <= 1 - inner_norm hB x by move: hx; nra.
    have hmul := mulr_ge0 hqy hxm.
    nra.
  exact: (le_trans h1 h2).
  + exists (inner_normalize hB (rank_one_coefficient_vector omega)); split.
    * by rewrite (inner_normalize_norm hB hq) // .
    * change (inner_norm hC (rank_one_map omega y
        (inner_normalize hB (rank_one_coefficient_vector omega))) =
          inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y).
      rewrite rank_one_map_normalized_value // inner_normZ.
      by rewrite ger0_norm // inner_norm_nonnegative.
Qed.

(** Source for [rank_one_map_hom_inner_self]: Allard 2.4, p. 422, proof:
    the Hilbert--Schmidt square of omega . eta is the product of the squared
    coefficient and image norms, by evaluation on an orthonormal basis.
    Supporting lemma. *)
Lemma rank_one_map_hom_inner_self (omega : Hom V R^o) (y : W) :
  hom_inner hB hC hb (rank_one_map omega y) (rank_one_map omega y) =
    B (rank_one_coefficient_vector omega) (rank_one_coefficient_vector omega) * C y y.
Proof.
rewrite (hom_inner_orthonormal_sum hB hC hb hb ho).
rewrite -(inner_norm_sqr hB (rank_one_coefficient_vector omega)).
rewrite (rank_one_coefficient_norm_sqr omega) big_distrl.
apply: eq_bigr=> i _; rewrite !rank_one_mapE.
by rewrite (inner_scale_square hC) /=.
Qed.

(** Source for [rank_one_map_hom_norm]: Allard 2.4, p. 422, proof: the
    Hilbert--Schmidt norm of omega . eta is the product of the coefficient and
    image norms. Taking square roots preserves all zero cases. Supporting
    lemma. *)
Lemma rank_one_map_hom_norm (omega : Hom V R^o) (y : W) :
  hom_norm hB hC hb (rank_one_map omega y) =
    inner_norm hB (rank_one_coefficient_vector omega) * inner_norm hC y.
Proof.
apply: inner_norm_value.
- exact: mulr_ge0 (inner_norm_nonnegative _ _) (inner_norm_nonnegative _ _).
- by rewrite exprMn !inner_norm_sqr rank_one_map_hom_inner_self.
Qed.

(** Source for [rank_one_map_norms_equal]: Allard 2.4, p. 422, proof: for the
    rank-one map occurring there, the operator norm and Hilbert--Schmidt norm
    agree. Direct formalisation of the generic rank-one assertion used after
    Allard's display. *)
Theorem rank_one_map_norms_equal (omega : Hom V R^o) (y : W) (L : R) :
  is_operator_norm hB hC (hom_as_linear (rank_one_map omega y)) L ->
  L = hom_norm hB hC hb (rank_one_map omega y).
Proof.
move=> hL; rewrite (rank_one_map_operator_norm hL) -rank_one_map_hom_norm.
by [].
Qed.

(** Source for [rank_one_map_rank_at_most_one]: Allard 2.4, p. 422:
    exterior_k(f o S) has rank at most one. This is the same statement for
    every rank-one map, proved by showing that its range is contained in the
    span of one vector. In the zero-map case the range has rank zero. *)
Theorem rank_one_map_rank_at_most_one (omega : Hom V R^o) (y : W) r :
  has_linear_rank (rank_one_map omega y) r -> (r <= 1)%N.
Proof.
move=> hr; case: (eqVneq (rank_one_coefficient_vector omega) 0)=> hq.
- have hzero := rank_one_map_zero_of_coefficient_zero y hq.
  have hr0 : has_linear_rank (rank_one_map omega y) 0%N :=
    (linear_rank_zeroP (rank_one_map omega y)).2 hzero.
  by rewrite (linear_rank_unique hr hr0).
- have hn : inner_norm hB (rank_one_coefficient_vector omega) != 0 by rewrite inner_norm_eq0.
  have hy : range_subspace (hom_as_linear (rank_one_map omega y)) y.
    pose c : R := inner_norm hB (rank_one_coefficient_vector omega).
    have hnorm : (hom_as_linear (rank_one_map omega y)
      (inner_normalize hB (rank_one_coefficient_vector omega))) =
        c *: y.
      by rewrite hom_as_linearE; exact: rank_one_map_normalized_value.
    exists (c^-1 *:
      inner_normalize hB (rank_one_coefficient_vector omega)).
    rewrite linearZ.
    rewrite hnorm.
    symmetry.
    rewrite /GRing.scale /=.
    by rewrite scalerA mulVf // scale1r.
  pose y' := @subspace_lift R W (range_subspace (hom_as_linear (rank_one_map omega y))) y hy.
destruct hr as [e he].
  apply: (@spanning_dimension_bound R
    (subspace_space (range_subspace (hom_as_linear (rank_one_map omega y))))
    r e he 1 (fun _ : 'I_1 => y'))=> v.
  have [x hx] := subspace_valP v.
  exists (fun _ : 'I_1 => omega x).
  apply: subspace_val_injective.
  rewrite linear_sum; under eq_bigr do rewrite linearZ.
  rewrite big_ord1.
  rewrite hx hom_as_linearE.
change (rank_one_map omega y x = (omega x : R) *: y).
exact: rank_one_mapE omega y x.
Qed.

End RankOneMaps.

Section ProjectorExterior.
Variable R : realType.
Variables n p k : nat.
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation Rn := (R_n R n).
Local Notation Rp := (R_n R p).
Local Notation Rk := (R_n R k).
Local Notation Bn := (@euclidean_inner_product R n).
Local Notation Bp := (@euclidean_inner_product R p).
Local Notation Bk := (@euclidean_inner_product R k).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hBk := (@euclidean_inner_productP R k).
Local Notation hBp := (@euclidean_inner_productP R p).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation hbk := (@coordinate_basisP R k).
Local Notation En := (exterior_power Rn k).
Local Notation Ep := (exterior_power Rp k).
Local Notation hEn := (@exterior_inner_productP R h2 Rn Bn hBn k).
Local Notation hEp := (@exterior_inner_productP R h2 Rp Bp hBp k).
Local Notation eb := (finite_ordinal_basis (@finite_e_lambda_basis R n Rn
  (@coordinate_basis R n) hbn h2 k)).
(** Source for [frame_exterior_coefficient]: Allard 2.4, p. 422, proof: the
    coefficient omega in exterior_k(f o S) = omega . eta, expressed by the
    top coordinate after the exterior adjoint of j. Definition. *)
Definition frame_exterior_coefficient (j : {linear Rk -> Rn}) : Hom En R^o :=
  hom_of_linear (linear_comp (@top_coordinate R h2 k Rk (@coordinate_basis R k) hbk)
    (exterior_power_map (inner_adjoint hBk hBn hbk j) k)).

(** Source for [frame_exterior_image]: Allard 2.4, p. 422, proof:
    eta = exterior_k(f o j)(zeta), where zeta is the top source vector.
    Definition. *)
Definition frame_exterior_image (L : Hom Rn Rp) (j : {linear Rk -> Rn}) : Ep :=
  exterior_power_map (hom_as_linear (hom_comp L (hom_of_linear j))) k
    (@top_vector R k Rk (@coordinate_basis R k)).

(** Source for [allard_2_4_rank_one_factor]: Allard 2.4, p. 422, proof:
    exterior_k(f o S) = omega . eta. The formula uses
    S = j o j^*, the top expansion on R^k and the definition of a rank-one
    linear map. No choice or seal is introduced. *)
Theorem allard_2_4_rank_one_factor (L : Hom Rn Rp) (u : 'I_k -> Rn)
    (j : {linear Rk -> Rn}) :
  (forall l, j (@coordinate_basis R k l) = u l) ->
  hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (frame_projector hBn u))) k) =
    rank_one_map (frame_exterior_coefficient j) (frame_exterior_image L j).
Proof.
move=> hju; apply: hom_ext=> z.
pose a := inner_adjoint hBk hBn hbk j.
have hfac : exterior_power_map (hom_as_linear (hom_comp L (frame_projector hBn u))) k z =
    exterior_power_map (hom_as_linear (hom_comp L (hom_of_linear j))) k (exterior_power_map a k z).
  rewrite exterior_power_map_composition; apply: exterior_power_map_ext=> x.
  rewrite hom_as_linearE.
  rewrite (hom_compE L (frame_projector hBn u) x).
have hframe : frame_projector hBn u x = j (a x) := frame_projector_factor hju x.
  have hleft : L (frame_projector hBn u x) = L (j (a x)) :=
    congr1 (fun v => L v) hframe.
  exact: eq_trans hleft (esym (hom_compE L (hom_of_linear j) (a x))).

rewrite hfac (@top_expansion R h2 k Rk (@coordinate_basis R k) hbk (exterior_power_map a k z)).
by rewrite linearZ rank_one_mapE.
Qed.

(** Source for [frame_exterior_imageE]: Allard 2.4, p. 422, the image vector
    eta is f(u_1) wedge ... wedge f(u_k). For k = 0 this is the a
    exterior product. Supporting evaluation formula. *)
Lemma frame_exterior_imageE (L : Hom Rn Rp) (u : 'I_k -> Rn) (j : {linear Rk -> Rn}) :
  (forall l, j (@coordinate_basis R k l) = u l) ->
  frame_exterior_image L j = e_lambda (fun i => L (u i)) (ord_tuple k).
Proof.
move=> hju; rewrite /frame_exterior_image !exterior_map_indexed_product.
congr (e_lambda _ (ord_tuple k)); apply/funext=> i.
by rewrite (hom_as_linearE (hom_comp L (hom_of_linear j)) (coordinate_basis R i)) hom_compE hju.
Qed.

(** Source for [allard_2_4_rank_at_most_one]: Allard 2.4, p. 422 and blueprint
    al:2.4: exterior_k(f o S) has rank at most one. The orthonormal frame
    representation of S makes this a direct consequence of the explicit
    rank-one factorisation. *)
Theorem allard_2_4_rank_at_most_one (L : Hom Rn Rp) (u : 'I_k -> Rn) r :
  orthonormal_family Bn u ->
  has_linear_rank (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (frame_projector hBn u))) k)) r -> (r <= 1)%N.
Proof.
move=> hu hr; have [j [hj hju]] := orthonormal_frame_map_exists hBn hu.
have [e [he ho]] := orthonormal_basis_exists_finite hEn eb.
rewrite (allard_2_4_rank_one_factor L hju) in hr.
exact: (@rank_one_map_rank_at_most_one R En Ep
  (@exterior_inner_form R h2 Rn Bn hBn k) hEn #|{:Lambda n k}| e he ho
  (frame_exterior_coefficient j) (frame_exterior_image L j) r hr).
Qed.

(** Source for [allard_2_4_hilbert_norm]: Allard 2.4, p. 422, first display of
    blueprint al:2.4: the Hilbert--Schmidt norm of exterior_k(f o S) equals
    its operator norm, which is the Jacobian retained in AllardJacobians.v.
    The proof uses the rank-one factorisation and the exterior orthonormal
    basis. Direct formalisation. *)
Theorem allard_2_4_hilbert_norm (L : Hom Rn Rp) (u : 'I_k -> Rn) :
  orthonormal_family Bn u ->
  hom_norm hEn hEp eb (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (frame_projector hBn u))) k)) =
    euclidean_linear_jacobian k (hom_comp L (frame_projector hBn u)).
Proof.
move=> hu; have [j [hj hju]] := orthonormal_frame_map_exists hBn hu.
  have [e [he ho]] := orthonormal_basis_exists_finite hEn eb.
  rewrite (allard_2_4_rank_one_factor L hju).
  symmetry.
  have hNorm : hom_norm hEn hEp eb (rank_one_map
      (frame_exterior_coefficient j) (frame_exterior_image L j)) =
    hom_norm hEn hEp he (rank_one_map
      (frame_exterior_coefficient j) (frame_exterior_image L j)).
    apply: inner_norm_value; first exact: inner_norm_nonnegative.
    by rewrite !inner_norm_sqr (hom_inner_basis_independent hEn hEp he eb).
  rewrite hNorm.
  apply: (@rank_one_map_norms_equal R En Ep
  (@exterior_inner_form R h2 Rn Bn hBn k)
  (@exterior_inner_form R h2 Rp Bp hBp k) hEn hEp #|{:Lambda n k}| e he ho
  (frame_exterior_coefficient j)
  (frame_exterior_image L j) (euclidean_linear_jacobian k (hom_comp L (frame_projector hBn u)))).
  have hP := exterior_operator_normP h2 hBn hBp hbn
    (hom_as_linear (hom_comp L (frame_projector hBn u))) k.
  pose factorE := allard_2_4_rank_one_factor L hju.
  have hE := congr1 (fun M : Hom En Ep => hom_as_linear M) factorE.
  case: hP => hBound hAttained; constructor.
  - move=> x hx; rewrite -hE; exact: hBound x hx.
  - have [x [hx hFx]] := hAttained; exists x; split=>//; rewrite -hE; exact: hFx.
Qed.

(** Source for [restricted_exterior_determinant]: Allard 2.4, p. 422, final
    display of its proof: eta squared equals the determinant of the
    adjoint-composite of f o j. This combines the existing top-exterior
    evaluation and determinant identities and includes the empty determinant
    in degree zero. *)
Theorem restricted_exterior_determinant (L : Hom Rn Rp) (u : 'I_k -> Rn)
    (j : {linear Rk -> Rn}) :
  (forall l, j (@coordinate_basis R k l) = u l) ->
  det h2 hbk (linear_comp (inner_adjoint hBk hBp hbk
      (hom_as_linear (hom_comp L (hom_of_linear j))))
    (hom_as_linear (hom_comp L (hom_of_linear j)))) =
      exterior_norm h2 hBp (frame_exterior_image L j) ^+ 2.
Proof.
move=> hju.
pose T := hom_comp L (hom_of_linear j).
pose F := hom_of_linear (exterior_power_map (hom_as_linear T) k).
pose z := e_lambda (@coordinate_basis R k) (ord_tuple k).
have hz : exterior_norm h2 hBk z = 1 := euclidean_top_product_unit_norm h2 k.
have hEval := @top_exterior_hom_evaluation_inner R h2 k p z hz F F.
have hDet := @top_hom_inner_determinant R h2 Rk Rp Bk Bp hBk hBp k
  (@coordinate_basis R k) hbk (hom_as_linear T) (hom_as_linear T).
by rewrite -hDet hEval exterior_norm_square.
Qed.

(** Source for [allard_2_4_determinant]: Allard 2.4, p. 422 and blueprint
    al:2.4: the Hilbert--Schmidt norm is the square root of the determinant
    of (f o j)^* o (f o j), with adjoints and compositions in Hom form and
    degree zero included. This is the missing determinant-form companion to
    the existing Gram/Jacobian theorem. *)
Theorem allard_2_4_determinant (L : Hom Rn Rp) (u : 'I_k -> Rn)
    (j : {linear Rk -> Rn}) :
  orthonormal_family Bn u ->
  (forall l, j (@coordinate_basis R k l) = u l) ->
  hom_norm hEn hEp eb (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (frame_projector hBn u))) k)) =
    Num.sqrt (det h2 hbk (linear_comp (inner_adjoint hBk hBp hbk
      (hom_as_linear (hom_comp L (hom_of_linear j))))
    (hom_as_linear (hom_comp L (hom_of_linear j))))).
Proof.
move=> hu hju; have hDet := restricted_exterior_determinant L hju.
rewrite (allard_2_4_hilbert_norm L hu) (allard_2_4 L hu).
rewrite (frame_exterior_imageE L hju) in hDet.
by rewrite hDet sqrtr_sqr ger0_norm // exterior_norm_nonnegative.
Qed.

(** Source for [allard_2_4_projector_rank_at_most_one]: Allard 2.4, p. 422,
    stated for S in G(n,k): exterior_k(f o S) has rank at most one. Direct
    conversion of the frame formulation via [projection_grassmann_frame]. *)
Theorem allard_2_4_projector_rank_at_most_one (L : Hom Rn Rp)
    (S : projection_grassmann R n k) r :
  has_linear_rank (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (set_val S : Hom Rn Rn))) k)) r -> (r <= 1)%N.
Proof.
move=> hr; have [u [hu hSu]] := projection_grassmann_frame S.
rewrite hSu in hr; have hR : has_linear_rank (hom_of_linear
  (exterior_power_map (hom_as_linear (hom_comp L (frame_projector hBn u))) k)) r := hr.
exact: allard_2_4_rank_at_most_one hu hR.
Qed.

(** Source for [allard_2_4_projector_hilbert_norm]: Allard 2.4, p. 422, for S
    in G(n,k): the exterior Hilbert--Schmidt norm equals the previously
    formalised Jacobian operator norm. Direct projector corollary. *)
Theorem allard_2_4_projector_hilbert_norm (L : Hom Rn Rp)
    (S : projection_grassmann R n k) :
  hom_norm hEn hEp eb (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (set_val S : Hom Rn Rn))) k)) =
    euclidean_linear_jacobian k (hom_comp L (set_val S : Hom Rn Rn)).
Proof.
have [u [hu hSu]] := projection_grassmann_frame S.
rewrite hSu; exact: allard_2_4_hilbert_norm hu.
Qed.

(** Source for [allard_2_4_projector_determinant]: Allard 2.4, p. 422, for S
    in G(n,k) and j mapping the coordinate source onto an orthonormal frame
    of im S: the exterior Hilbert--Schmidt norm is the adjoint-composite
    determinant square root. Direct projector corollary, including k = 0. *)
Theorem allard_2_4_projector_determinant (L : Hom Rn Rp)
    (S : projection_grassmann R n k) (j : {linear Rk -> Rn})
    (u : 'I_k -> Rn) :
  orthonormal_family Bn u ->
  (forall l, j (@coordinate_basis R k l) = u l) ->
  (set_val S : Hom Rn Rn) = frame_projector hBn u ->
  hom_norm hEn hEp eb (hom_of_linear (exterior_power_map
      (hom_as_linear (hom_comp L (set_val S : Hom Rn Rn))) k)) =
    Num.sqrt (det h2 hbk (linear_comp (inner_adjoint hBk hBp hbk
      (hom_as_linear (hom_comp L (hom_of_linear j))))
    (hom_as_linear (hom_comp L (hom_of_linear j))))).
Proof.
move=> hu hju hSu; rewrite hSu; exact: allard_2_4_determinant hu hju.
Qed.

End ProjectorExterior.
