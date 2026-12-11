(** Federer (1969), 4.5.9, proof of (1), p. 486: the degree of the
    homeomorphism h(y) = (y_1, ..., y_n, y_(n+1) + f(y_1, ..., y_n)) of
    R^(n+1) on any set A, used with 4.1.26, p. 383, to compute
    h_#(E^(n+1) restricted A).  Proved: a linear endomorphism of R^m with
    lower triangular coordinates f(e_i)_j = 0 (j < i) has determinant
    prod_i f(e_i)_i (1.3.4, p. 16); every differential D of h satisfies
    p o D = p and D(e_(n+1)) = e_(n+1), hence det D = 1; the signed
    degree of h|A (4.1.26) equals the characteristic function of h(A)
    wherever it is defined.  No hypothesis on f is needed here. *)
From mathcomp Require Import fingroup perm.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanCoordinateTopology EuclideanLinearMaps
  ExteriorDeterminant ExteriorLeibniz InversionCount TriangularPermutation
  NormDifferentialUP NormDifferentialLine NormedCurveDerivativeUP
  NormedCurveLinearMap NormIteratedDirectionalUP LipschitzDegreeSealed
  LipschitzDegreeFibreGraph LipschitzDegreePointValues
  CharacteristicFunctionUP CharacteristicFunctionSealed
  TensorUP NumericalSumSingleSupport PartialFunctionUP
  PartialFunctionExtensionUP
  EuclideanBlockCoordinates NormalTopSlab SubgraphGraphMap
  SubgraphShearLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphTriangularDet.
Variable R : realType.
Variable m : nat.
Local Notation V := (R_n R m).
Local Notation eps := (@coordinate_basis R m).

(** Source for [subgraph_triangular_det_index]: det f = sum_sigma
    index(sigma) prod_i a_(i, sigma(i)), Federer 1.3.4, p. 16, applied to
    coefficients with a_(i,j) = 0 for j < i, where only sigma = 1
    contributes; used for det Dh = 1 in 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_triangular_det_index (F : {linear V -> V}) :
  (forall i j : 'I_m, (j < i)%N -> F (eps i) j = 0) ->
  euclidean_det F = FedererPermutation.index R (1%g : 'S_m) *
    \prod_i F (eps i) i.
Proof.
move=> hF; rewrite /euclidean_det.
have hb i : F (eps i) = \sum_j F (eps i) j *: eps j.
  by rewrite euclidean_coordinate_expansion.
rewrite (det_formula _ _ hb) (bigD1 1%g) //= [X in _ + X]big1 ?addr0.
  by under eq_bigr => i _ do rewrite perm1.
move=> s hs; have [i hi] := permutation_lower hs.
by rewrite (bigD1 i) //= hF // mul0r mulr0.
Qed.

(** Source for [subgraph_triangular_det]: the determinant of a linear
    map of R^m with triangular coordinates is the product of the diagonal
    coordinates, Federer 1.3.4, p. 16 (index(1) = 1 from det 1 = 1); used
    for det Dh = 1 in 4.5.9, proof of (1), p. 486.  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_triangular_det (F : {linear V -> V}) :
  (forall i j : 'I_m, (j < i)%N -> F (eps i) j = 0) ->
  euclidean_det F = \prod_i F (eps i) i.
Proof.
move=> hF; rewrite subgraph_triangular_det_index //.
have hI : forall i j : 'I_m, (j < i)%N -> linear_id V (eps i) j = 0.
  move=> i j hij; rewrite /= /coordinate_basis ffunE; case: eqP => // hji.
  by rewrite hji ltnn in hij.
have := subgraph_triangular_det_index hI.
rewrite euclidean_det_id big1 ?mulr1; last first.
  by move=> i _; rewrite /= /coordinate_basis ffunE eqxx.
by move=> <-; rewrite mul1r.
Qed.
End SubgraphTriangularDet.

Section SubgraphShearDegree.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation e := (@coordinate_basis R (n + 1) (rshift n ord0)).

(** Source for [subgraph_projection_value]: p(y)_i = y_i for i <= n,
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_projection_value (y : X) (i : 'I_n) : p y i = y (lshift 1 i).
Proof. by rewrite /= ffunE. Qed.

(** Source for [subgraph_vector_eq]: y is determined by p(y) and
    Y_(n+1)(y), Federer 4.5.8, p. 481 (block identification 2.6.5,
    p. 120), as used in 4.5.9, proof of (1), p. 486.  Supporting
    lemma. *)
Lemma subgraph_vector_eq (y z : X) : p y = p z -> Y y = Y z -> y = z.
Proof.
move=> hp hY.
by rewrite -(subgraph_join_split y) -(subgraph_join_split z) hp hY.
Qed.

(** Source for [subgraph_vertical_projection]: p(e_(n+1)) = 0, Federer
    4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_vertical_projection : p e = 0.
Proof.
apply/ffunP => i; rewrite subgraph_projection_value ffunE /coordinate_basis.
rewrite ffunE; case: eqP => // /(congr1 val) /= hi.
by move: (ltn_ord i); rewrite hi addn0 ltnn.
Qed.

(** Source for [subgraph_vertical_height]: Y_(n+1)(e_(n+1)) = 1,
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_vertical_height : Y e = 1.
Proof. by rewrite normal_top_height_value /coordinate_basis ffunE eqxx. Qed.
(** Source for [subgraph_projection_vertical_shift]: p(y + t e_(n+1)) =
    p(y), Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_projection_vertical_shift (y : X) t : p (y + t *: e) = p y.
Proof.
apply/ffunP => i; rewrite !subgraph_projection_value !ffunE /coordinate_basis.
rewrite (_ : (lshift 1 i == rshift n ord0) = false) ?scaler0 ?addr0 //.
apply/negbTE/eqP => /(congr1 val) /=; rewrite addn0 => hi.
by move: (ltn_ord i); rewrite hi ltnn.
Qed.

(** Source for [subgraph_height_vertical_shift]: Y_(n+1)(y + t e_(n+1))
    = Y_(n+1)(y) + t, Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma subgraph_height_vertical_shift (y : X) t : Y (y + t *: e) = Y y + t.
Proof.
rewrite !normal_top_height_value !ffunE /coordinate_basis eqxx.
by congr (_ + _); exact: mulr1.
Qed.

Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).

(** Source for [subgraph_punctured_constant]: a limit of a function that
    is constant off 0 is that constant (uniqueness of limits, Federer
    2.9.22, p. 167, as used for the differentials of 3.1.1, p. 209).
    Supporting lemma (supplied proof detail for 4.5.9, p. 486). *)
Lemma subgraph_punctured_constant (E : lmodType R) (N : E -> R)
    (hN : is_real_norm N) (u : R -> E) a b :
  punctured_norm_limit N u a -> (forall t, t != 0 -> u t = b) -> a = b.
Proof.
move=> ha hu; apply: (punctured_norm_limit_unique hN ha) => eps heps.
exists 1; split; first exact: ltr01.
move=> t /andP [ht _]; rewrite hu -?normr_gt0 // subrr.
by rewrite (real_seminorm_zero hN.1).
Qed.

Variable f : Z -> R.
Local Notation h := (subgraph_shear f).

(** Source for [subgraph_shear_vertical]: h(y + t e_(n+1)) = h(y) +
    t e_(n+1) for the map h of Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_shear_vertical y t : h (y + t *: e) = h y + t *: e.
Proof.
apply: subgraph_vector_eq.
  rewrite subgraph_shear_projection !subgraph_projection_vertical_shift.
  by rewrite subgraph_shear_projection.
rewrite subgraph_shear_height !subgraph_projection_vertical_shift.
by rewrite !subgraph_height_vertical_shift subgraph_shear_height addrAC.
Qed.

(** Source for [subgraph_shear_differential_projection]: p o Dh(x) = p,
    since p o h = p (Federer 4.5.9, proof of (1), p. 486; differential of
    3.1.1, p. 209).  Supporting lemma (supplied proof detail). *)
Lemma subgraph_shear_differential_projection x (D : Hom X X) :
  has_norm_differential NX NX (fun _ => True) h x D ->
  forall v, p (D v) = p v.
Proof.
move=> hD v; have [_ hl] := norm_differential_line hNX hNX hD v.
have hp : norm_bounded_linear NX NZ p.
  by exists 1; split => // w; rewrite mul1r; exact: subgraph_projection_norm.
apply: (subgraph_punctured_constant hNZ
  (punctured_norm_limit_bounded_linear hNX hp hl)) => t ht.
have -> : p (t^-1 *: (h (x + t *: v) - h x)) =
    t^-1 *: (p (h (x + t *: v)) - p (h x)) by rewrite linearZ linearB.
rewrite !subgraph_shear_projection.
have -> : p (x + t *: v) - p x = t *: p v.
  by rewrite linearD linearZ addrAC subrr add0r.
by rewrite scalerA mulVf // scale1r.
Qed.

(** Source for [subgraph_shear_differential_vertical]: Dh(x)(e_(n+1)) =
    e_(n+1), Federer 4.5.9, proof of (1), p. 486 (3.1.1, p. 209).
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_shear_differential_vertical x (D : Hom X X) :
  has_norm_differential NX NX (fun _ => True) h x D -> D e = e.
Proof.
move=> hD; have [_ hl] := norm_differential_line hNX hNX hD e.
apply: (subgraph_punctured_constant hNX hl) => t ht.
by rewrite subgraph_shear_vertical addrAC subrr add0r scalerA mulVf // scale1r.
Qed.

(** Source for [subgraph_shear_differential_det]: det Dh(x) = 1 wherever
    h is differentiable, Federer 4.5.9, proof of (1), p. 486, where 4.1.26
    is applied to h (1.3.4, p. 16).  Supporting lemma (supplied proof
    detail). *)
Lemma subgraph_shear_differential_det x (D : Hom X X) :
  has_norm_differential NX NX (fun _ => True) h x D ->
  euclidean_det (hom_as_linear D) = 1.
Proof.
move=> hD.
have hlow (j : 'I_(n + 1)) (hj : (j < n)%N) w : D w j = w j.
  move: (subgraph_shear_differential_projection hD w).
  move=> /(congr1 (fun z : Z => z (Ordinal hj))).
  by rewrite !subgraph_projection_value (_ : lshift 1 _ = j) //; exact/val_inj.
rewrite subgraph_triangular_det.
  apply: big1 => i _; rewrite hom_as_linearE; case: (ltnP i n) => hi.
    by rewrite hlow // /coordinate_basis ffunE eqxx.
  have -> : i = rshift n ord0.
    apply/val_inj => /=; rewrite addn0; apply/anti_leq; rewrite hi andbT.
    by rewrite -ltnS -[n.+1]addn1 ltn_ord.
  rewrite (subgraph_shear_differential_vertical hD).
  by rewrite /coordinate_basis ffunE eqxx.
move=> i j hji; rewrite hom_as_linearE hlow; last first.
  by apply: leq_trans hji _; rewrite -ltnS -[n.+1]addn1 ltn_ord.
rewrite /coordinate_basis ffunE; case: eqP => // hij.
by rewrite hij ltnn in hji.
Qed.

(** Source for [subgraph_shear_degree]: the degree of h|A (4.1.26,
    p. 383) is the characteristic function of h(A) wherever defined,
    because h is univalent and sign det Dh = 1; used in "use 4.1.26 ...
    to compute S", Federer 4.5.9, proof of (1), p. 486.  Supporting
    theorem (supplied proof detail). *)
Theorem subgraph_shear_degree (A : set X) :
  is_partial_function_total_extension (LipschitzDegree.value R (n + 1) h A)
    (CharacteristicFunction.value R (h @` A)).
Proof.
move=> y a hya; have hchi := CharacteristicFunction.laws R (h @` A).
case: (pselect ((h @` A) y)) => hy; last first.
  rewrite (characteristic_off_set hchi hy).
  have h0 := lipschitz_degree_outside_image hy.
  exact: (partial_function_single_valued h0 hya).
rewrite (characteristic_on_set hchi hy); case: hy => x hx hxy.
have [w [hw hsum]] := (lipschitz_degree_fibre_graph h A y a).1 hya.
have [D [hD hDw]] := hw x hx hxy.
have hinj : injective h := can_inj (subgraph_shearK f).
rewrite (@numerical_sum_single_support _ _ _ _ x) in hsum; last 2 first.
- by split.
- by move=> z [_ hz]; rewrite -hxy in hz; rewrite (hinj _ _ hz) eqxx.
case: hsum => hwa.
by rewrite -hwa -hDw (subgraph_shear_differential_det hD) sgr1.
Qed.
End SubgraphShearDegree.
