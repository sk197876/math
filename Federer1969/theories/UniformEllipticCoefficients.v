(** Federer (1969), 5.2.11, p. 547, and 5.2.13, p. 551: the symbols
    S_xi of 5.2.11 as functions of the coefficients
      Y_(i,j;i',l) = Y(X_i v_j, X_i' v_l)
    of the form Y. A family of coefficients a, indexed by the
    quadruples t = (i, i', j, l), is a point of R^P with
    P = m m k k (through the enumeration rank of the quadruples), and
      S^a_u(y) = sum_t a_t u_i u_i' (y . v_j) v_l.
    The coefficients of a form Y give S^a_u = S_u. The set of
    coefficient families with a positive rank-one (Legendre-Hadamard)
    bound
      c |u|^2 |y|^2 <= S^a_u(y) . y
    is open in R^P; for such a and u <> 0 the map S^a_u is univalent
    and (a, u) |-> (S^a_u)^(-1)(y) is of class infinity, by 3.1.11,
    p. 220, applied with a as additional variables. This is the
    smooth dependence on the form needed for the compactness argument
    replacing the analysis of the constructions in 5.2.13, p. 551. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals ring lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormDifferentialUP NormOperatorNormUP ContinuousOperatorUP
  ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearNorm ContinuousMultilinearOne NormClassHigherUP
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormRegularityFiniteSum NormRegularityLinearMaps
  NormClassHigherOperatorInverseField EuclideanCoordinateMetric
  EuclideanCoordinateTopology EuclideanLinearMaps EuclideanRankOneInner
  EuclideanHomInnerCharts SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms SphereIntegralProfile SphereIntegralBlock
  SphereIntegralParametric EllipticSymbolOperator EllipticSymbolInverse
  UniformSphereKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CoordinateClass.
Variable R : realType.
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation NE := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNE := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNR := (scalar_absolute_value_norm R).

(** Source for [coordinate_class]: the coordinate x |-> x_i of R^n
    is linear, hence of class infinity on every open set, Federer
    3.1.11, p. 221. *)
Lemma coordinate_class (B : E -> Prop) (i : 'I_n) k :
  (forall x, B x -> norm_domain_interior NE B x) ->
  norm_class hNE hNR B (fun x : E => (x i : R^o)) k.
Proof.
move=> hB.
pose L := hom_of_linear (@sphere_coordinate_functional R n i).
have hL : norm_bounded_linear NE (fun t : R^o => `|t|) L.
  exists 1; split; first exact: ler01.
  move=> x; rewrite mul1r hom_of_linearE.
  exact: euclidean_coordinate_norm_bound.
have h := @norm_class_linear R E R^o NE (fun t : R^o => `|t|) hNE hNR B L k
  hB hL.
apply: (norm_class_domain_agreement _ h)=> x _.
by rewrite hom_of_linearE.
Qed.

(** Source for [euclidean_norm_coordinate_sum]: |x| <= sum_i |x_i|
    in R^n, Federer 1.7.1, p. 27. *)
Lemma euclidean_norm_coordinate_sum (x : E) : NE x <= \sum_i `|x i|.
Proof.
rewrite -{1}(euclidean_coordinate_expansion x).
apply: le_trans (real_seminorm_sum hNE.1 _) _.
apply: ler_sum=> i _.
rewrite (real_seminorm_scale hNE.1) coordinate_basis_inner_norm mulr1.
exact: lexx.
Qed.
End CoordinateClass.

Section CoefficientSymbol.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation I := ('I_m * 'I_m * 'I_k * 'I_k)%type.
Local Notation P := #|{: 'I_m * 'I_m * 'I_k * 'I_k}|.
Local Notation Ac := (R_n R #|{: 'I_m * 'I_m * 'I_k * 'I_k}|).
Local Notation v := (@coordinate_basis R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NA := (inner_norm (@euclidean_inner_productP R P)).
Local Notation hNA := (inner_norm_real_norm (@euclidean_inner_productP R P)).

(** Source for [coefficient_symbol]: Federer 5.2.11, p. 547, the
    coordinate formula of S_u for the coefficient family a,
      S^a_u(y) = sum_(i, i', j, l) a_(i,i',j,l) u_i u_i' (y . v_j) v_l. *)
Definition coefficient_symbol (a : Ac) (u : X) (y : Y) : Y :=
  \sum_(t : I) (a (enum_rank t) * (u t.1.1.1 * u t.1.1.2) *
    dotY y (v t.1.2)) *: v t.2.

(** Source for [coefficient_symbol_linear]: S^a_u is linear,
    Federer 5.2.11, p. 547. *)
Lemma coefficient_symbol_linear (a : Ac) (u : X) :
  linear (coefficient_symbol a u).
Proof.
move=> c y z; rewrite /coefficient_symbol scaler_sumr -big_split.
apply: eq_bigr=> t _ /=.
rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalerA -scalerDl; congr (_ *: _); rewrite ?scalar_scaleE; ring.
Qed.

(** Source for [coefficient_symbol_add]: S^(a+b)_u = S^a_u + S^b_u,
    Federer 5.2.11, p. 547. *)
Lemma coefficient_symbol_add (a b : Ac) (u : X) (y : Y) :
  coefficient_symbol (a + b) u y =
    coefficient_symbol a u y + coefficient_symbol b u y.
Proof.
rewrite /coefficient_symbol -big_split; apply: eq_bigr=> t _ /=.
by rewrite -scalerDl ffunE; congr (_ *: _); ring.
Qed.

(** Source for [coefficient_symbol_pairing]: Federer 5.2.11, p. 547,
    S^a_u(y) . w = sum_t a_t u_i u_i' y_j w_l. *)
Lemma coefficient_symbol_pairing (a : Ac) (u : X) (y w : Y) :
  dotY (coefficient_symbol a u y) w =
  \sum_(t : I) a (enum_rank t) * (u t.1.1.1 * u t.1.1.2) *
    (y t.1.2 * w t.2).
Proof.
rewrite /coefficient_symbol (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> t _; rewrite (bilZl (inner_bilinear hY)).
rewrite euclidean_inner_basis (inner_symmetric hY) euclidean_inner_basis.
by rewrite scalar_scaleE; ring.
Qed.

(** Source for [coefficient_symbol_pairing_bound]: Federer 5.2.11,
    p. 547, |S^a_u(y) . w| <= P |a| |u|^2 |y| |w|. *)
Lemma coefficient_symbol_pairing_bound (a : Ac) (u : X) (y w : Y) :
  `|dotY (coefficient_symbol a u y) w| <=
    P%:R * NA a * N u ^+ 2 * NY y * NY w.
Proof.
rewrite coefficient_symbol_pairing.
apply: le_trans (ler_norm_sum _ _ _) _.
have -> : P%:R * NA a * N u ^+ 2 * NY y * NY w =
    \sum_(t : I) NA a * (N u * N u) * (NY y * NY w).
  by rewrite sumr_const -mulr_natl; ring.
apply: ler_sum=> t _.
rewrite !normrM.
have hna := euclidean_coordinate_norm_bound (enum_rank t) a.
have hu1 := euclidean_coordinate_norm_bound t.1.1.1 u.
have hu2 := euclidean_coordinate_norm_bound t.1.1.2 u.
have hy := euclidean_coordinate_norm_bound t.1.2 y.
have hw := euclidean_coordinate_norm_bound t.2 w.
apply: ler_pM.
- by rewrite !mulr_ge0.
- by rewrite mulr_ge0.
- apply: ler_pM=> //; first by rewrite mulr_ge0.
  by apply: ler_pM.
- by apply: ler_pM.
Qed.

(** Source for [coefficient_rank_one_bound]: the rank-one
    (Legendre-Hadamard) condition with constant c for the coefficient
    family a, Federer 5.2.3, p. 538, and 5.2.11, p. 547:
      c |u|^2 |y|^2 <= S^a_u(y) . y. *)
Definition coefficient_rank_one_bound (a : Ac) (c : R) : Prop :=
  forall (u : X) (y : Y), c * N u ^+ 2 * NY y ^+ 2 <=
    dotY (coefficient_symbol a u y) y.

(** Source for [coefficient_elliptic]: a has a positive rank-one
    bound, Federer 5.2.3, p. 538. *)
Definition coefficient_elliptic (a : Ac) : Prop :=
  exists c, 0 < c /\ coefficient_rank_one_bound a c.

(** Source for [coefficient_elliptic_interior]: the set of
    coefficient families with a positive rank-one bound is open in
    R^P; if a has the bound c, every b with |b - a| < c / (2 (P + 1))
    has the bound c / 2. *)
Lemma coefficient_elliptic_interior (a : Ac) :
  coefficient_elliptic a -> norm_domain_interior NA coefficient_elliptic a.
Proof.
move=> [c [hc hb]].
have hP : 0 <= P%:R :> R by [].
pose r := c / (2 * (P%:R + 1)).
have hr : 0 < r by rewrite divr_gt0 // mulr_gt0 // ltr_wpDl.
exists r; split=> // h hh.
exists (c / 2); split; first by rewrite divr_gt0.
move=> u y.
rewrite coefficient_symbol_add.
have hBound := coefficient_symbol_pairing_bound h u y y.
have hNh : P%:R * NA h <= c / 2.
  have h1 : P%:R * NA h <= (P%:R + 1) * r.
    apply: ler_pM=> //; first exact: inner_norm_nonnegative.
      by rewrite lerDl.
    exact: ltW.
  have hP1 : P%:R + 1 != 0 :> R by rewrite gt_eqF // ltr_wpDl.
  apply: le_trans h1 _.
  by rewrite /r mulrCA invfM [(_ + 1) * _]mulrCA mulfV // mulr1.
have hs : 0 <= N u ^+ 2 * NY y ^+ 2 by rewrite mulr_ge0 // exprn_ge0 //
  inner_norm_nonnegative.
have hlo : - (P%:R * NA h * N u ^+ 2 * NY y * NY y) <=
    dotY (coefficient_symbol h u y) y.
  by rewrite lerNl; apply: le_trans (ler_norm _) _; rewrite normrN.
have hmid : P%:R * NA h * N u ^+ 2 * NY y * NY y <=
    c / 2 * (N u ^+ 2 * NY y ^+ 2).
  have -> : P%:R * NA h * N u ^+ 2 * NY y * NY y =
      (P%:R * NA h) * (N u ^+ 2 * NY y ^+ 2) by rewrite expr2; ring.
  exact: ler_wpM2r.
rewrite (bilDl (inner_bilinear hY)).
have ha : c * (N u ^+ 2 * NY y ^+ 2) <= dotY (coefficient_symbol a u y) y.
  by rewrite mulrA; exact: hb u y.
have -> : c / 2 * N u ^+ 2 * NY y ^+ 2 = c / 2 * (N u ^+ 2 * NY y ^+ 2).
  by rewrite !mulrA.
move: ha hlo hmid; set s := N u ^+ 2 * NY y ^+ 2.
move=> ha hlo hmid.
lra.
Qed.

(** Source for [coefficient_symbol_kernel]: Federer 5.2.11, p. 547.
    If a has the rank-one bound c > 0, u <> 0 and S^a_u(y) = 0, then
    y = 0. *)
Lemma coefficient_symbol_kernel (a : Ac) (c : R) (u : X) (y : Y) :
  0 < c -> coefficient_rank_one_bound a c -> u != 0 ->
  coefficient_symbol a u y = 0 -> y = 0.
Proof.
move=> hc hb hu hS.
have h0 : dotY 0 y = 0.
  by rewrite -(scale0r (0 : Y)) (bilZl (inner_bilinear hY)) scale0r.
have h := hb u y; rewrite hS h0 in h.
have hNu : 0 < N u by rewrite (inner_norm_gt0 hX).
have hcu : 0 < c * N u ^+ 2 by rewrite mulr_gt0 // exprn_gt0.
have hy2 : NY y ^+ 2 <= 0 by rewrite -(pmulr_rle0 _ hcu).
apply/eqP; rewrite -(inner_norm_eq0 hY) -sqrf_eq0 eq_le hy2 sqr_ge0.
by [].
Qed.

(** Source for [coefficient_symbol_hom]: the linear map S^a_u of
    R^k, Federer 5.2.11, p. 547. *)
Definition coefficient_symbol_hom (a : Ac) (u : X) : Hom Y Y :=
  @HomMap R Y Y (coefficient_symbol a u)
    (introT (asboolP _) (coefficient_symbol_linear a u)).

(** Source for [coefficient_symbol_inverse]: Federer 5.2.11, p. 547:
    S^a_u is univalent for u <> 0, hence a linear automorphism of R^k
    (1.3.4, p. 16). *)
Lemma coefficient_symbol_inverse (a : Ac) (u : X) :
  coefficient_elliptic a -> u != 0 ->
  exists g : Hom Y Y, (forall y, g (coefficient_symbol a u y) = y) /\
    (forall y, coefficient_symbol a u (g y) = y).
Proof.
move=> [c [hc hb]] hu.
have hinj : injective (hom_as_linear (coefficient_symbol_hom a u)).
  move=> y z hyz.
  change (coefficient_symbol a u y = coefficient_symbol a u z) in hyz.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (coefficient_symbol_kernel hc hb hu).
  by rewrite (linB (coefficient_symbol_linear a u)) hyz subrr.
have [g [hgf hfg]] := euclidean_linear_inverse hinj.
by exists (hom_of_linear g); split=> y; [exact: hgf y|exact: hfg y].
Qed.

(** Source for [coefficient_symbol_inv]: Federer 5.2.11, p. 548, the
    inverse (S^a_u)^(-1), chosen as an inverse of S^a_u whenever one
    exists (and 0 otherwise), as [elliptic_symbol_inv]. *)
Definition coefficient_symbol_inv (a : Ac) (u : X) : Hom Y Y :=
  if pselect (exists g : Hom Y Y,
    (forall y, g (coefficient_symbol a u y) = y) /\
    (forall y, coefficient_symbol a u (g y) = y))
  is left h then projT1 (cid h) else 0.

(** Source for [coefficient_symbol_inv_spec]: Federer 5.2.11,
    p. 547. *)
Lemma coefficient_symbol_inv_spec (a : Ac) (u : X) :
  coefficient_elliptic a -> u != 0 ->
  (forall y, coefficient_symbol_inv a u (coefficient_symbol a u y) = y) /\
  (forall y, coefficient_symbol a u (coefficient_symbol_inv a u y) = y).
Proof.
move=> ha hu; rewrite /coefficient_symbol_inv; case: pselect=> [h|hn].
  by case: cid.
by case: hn; exact: coefficient_symbol_inverse.
Qed.
End CoefficientSymbol.

Section CoefficientField.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation I := ('I_m * 'I_m * 'I_k * 'I_k)%type.
Local Notation P := #|{: 'I_m * 'I_m * 'I_k * 'I_k}|.
Local Notation Ac := (R_n R #|{: 'I_m * 'I_m * 'I_k * 'I_k}|).
Local Notation Z := (R_n R (P + m)).
Local Notation v := (@coordinate_basis R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation NA := (inner_norm (@euclidean_inner_productP R P)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (P + m))).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (P + m))).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation pr1 := (@block_first R P m).
Local Notation pr2 := (@block_last R P m).
Local Notation Pe := (@ContinuousMultilinear.space R 1 Y Y NY NY hNY hNY).
Local Notation hPe := (@ContinuousMultilinear.laws R 1 Y Y NY NY hNY hNY).
Local Notation PN := (@ContinuousMultilinear.norm R 1 Y Y NY NY hNY hNY).
Local Notation ep := (continuous_multilinear_one_evaluation hPe).
Local Notation hPN := (continuous_multilinear_norm_is_norm hNY hPe).
Local Notation Dom := (@block_domain R P m (@coefficient_elliptic R m k)).

(** Source for [coefficient_unit_fun]: the linear map
    y |-> (y . v_j) v_l of R^k, Federer 5.2.11, p. 547. *)
Definition coefficient_unit_fun (j l : 'I_k) (y : Y) : Y := dotY y (v j) *: v l.

(** Source for [coefficient_unit_linear]: Federer 5.2.11, p. 547. *)
Lemma coefficient_unit_linear (j l : 'I_k) : linear (coefficient_unit_fun j l).
Proof.
move=> c y z; rewrite /coefficient_unit_fun.
rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalerDl scalerA.
Qed.

(** Source for [coefficient_unit]: Federer 5.2.11, p. 547. *)
Definition coefficient_unit (j l : 'I_k) : Hom Y Y :=
  @HomMap R Y Y (coefficient_unit_fun j l)
    (introT (asboolP _) (coefficient_unit_linear j l)).

(** Source for [coefficient_symbol_field]: Federer 5.2.11, p. 547,
    the map (a, u) |-> S^a_u into the space of endomorphisms of R^k,
    a polynomial in the coordinates of (a, u). *)
Definition coefficient_symbol_field (z : Z) : Pe :=
  \sum_(t : I) ((pr1 z) (enum_rank t) * ((pr2 z) t.1.1.1 * (pr2 z) t.1.1.2))
    *: endomorphism_lift (coefficient_unit t.1.2 t.2).

(** Source for [coefficient_symbol_field_evaluation]: Federer 5.2.11,
    p. 547. *)
Lemma coefficient_symbol_field_evaluation (z : Z) (y : Y) :
  ep (coefficient_symbol_field z) y = coefficient_symbol (pr1 z) (pr2 z) y.
Proof.
rewrite /coefficient_symbol_field linear_sum hom_sumE.
apply: eq_bigr=> t _; rewrite linearZ hom_scaleE.
rewrite (congr1 (fun L : Hom Y Y => L y) (endomorphism_liftE _)).
change (((pr1 z) (enum_rank t) * ((pr2 z) t.1.1.1 * (pr2 z) t.1.1.2)) *:
  (dotY y (v t.1.2) *: v t.2) =
  ((pr1 z) (enum_rank t) * ((pr2 z) t.1.1.1 * (pr2 z) t.1.1.2) *
    dotY y (v t.1.2)) *: v t.2).
by rewrite scalerA.
Qed.

(** Source for [coefficient_symbol_field_class]: (a, u) |-> S^a_u is
    a polynomial map, hence of class infinity on every open set,
    Federer 3.1.11, p. 221. *)
Lemma coefficient_symbol_field_class (B : Z -> Prop) j :
  (forall z, B z -> norm_domain_interior NZ B z) ->
  norm_class hNZ hPN B coefficient_symbol_field j.
Proof.
move=> hB.
have hId := block_identity_class j hB.
have hA p : norm_class hNZ hNR B (fun z : Z => ((pr1 z) p : R^o)) j.
  have h := block_first_class hId.
  have hc := @coordinate_class R _ (fun _ => True) p j
    (fun a (_ : True) => ex_intro _ 1 (conj ltr01 (fun _ _ => Logic.I))).
  have hcomp := @norm_class_compose_on R Z Ac R^o NZ NA _ hNZ
    (inner_norm_real_norm _) hNR B (fun _ => True) _ _ j (fun _ _ => Logic.I)
    h hc.
  by apply: (norm_class_domain_agreement _ hcomp).
have hU i : norm_class hNZ hNR B (fun z : Z => ((pr2 z) i : R^o)) j.
  have h := block_last_class hId.
  have hc := @coordinate_class R _ (fun _ => True) i j
    (fun a (_ : True) => ex_intro _ 1 (conj ltr01 (fun _ _ => Logic.I))).
  have hcomp := @norm_class_compose_on R Z X R^o NZ _ _ hNZ
    (inner_norm_real_norm _) hNR B (fun _ => True) _ _ j (fun _ _ => Logic.I)
    h hc.
  by apply: (norm_class_domain_agreement _ hcomp).
apply: norm_class_finite_sum=> // t.
apply: norm_class_scalar_product; last exact: norm_class_constant.
exact: (norm_class_scalar_product (hA _)
  (norm_class_scalar_product (hU _) (hU _))).
Qed.

(** Source for [coefficient_symbol_inverse_class]: Federer 3.1.11,
    p. 220, applied to (a, u) |-> S^a_u on the open set of pairs with
    a elliptic and u <> 0: for every y the map
    (a, u) |-> (S^a_u)^(-1)(y) is of class infinity there. *)
Theorem coefficient_symbol_inverse_class (y : Y) :
  norm_class_all_orders hNZ hNY Dom
    (fun z => coefficient_symbol_inv (pr1 z) (pr2 z) y).
Proof.
move=> j.
have hDom : forall z, Dom z -> norm_domain_interior NZ Dom z.
  exact: (block_domain_interior (@coefficient_elliptic_interior R m k)).
pose G z := endomorphism_lift (coefficient_symbol_inv (pr1 z) (pr2 z)).
pose V i := @ContinuousMultilinear.space R i Z Pe NZ PN hNZ hPN.
pose ev i := @ContinuousMultilinear.evaluation R i Z Pe NZ PN hNZ hPN.
pose VN i := @ContinuousMultilinear.norm R i Z Pe NZ PN hNZ hPN.
pose hV i := @ContinuousMultilinear.laws R i Z Pe NZ PN hNZ hPN.
have hInv (z : Z) : Dom z ->
    (forall x, ep (G z) (ep (coefficient_symbol_field z) x) = x) /\
    (forall x, ep (coefficient_symbol_field z) (ep (G z) x) = x).
  move=> [ha hu]; have [h1 h2] := coefficient_symbol_inv_spec ha hu.
  rewrite /G endomorphism_liftE.
  by split=> x; rewrite coefficient_symbol_field_evaluation ?h1 ?h2.
have hG : norm_class hNZ hPN Dom G j.
  exact: (@norm_class_higher_operator_inverse_field R Z Y Y Pe Pe NZ NY NY
    hNZ hNY hNY ep PN ep PN (endomorphism_operator_space R k)
    (endomorphism_operator_space R k) V V ev VN ev VN hV hV Dom
    coefficient_symbol_field G j hInv (coefficient_symbol_field_class j hDom)).
have h := norm_class_postcompose_linear hNY (evaluation_hom_bounded y) hG.
apply: (norm_class_domain_agreement _ h)=> z _.
exact: (congr1 (fun L : Hom Y Y => L y) (endomorphism_liftE _)).
Qed.
End CoefficientField.
