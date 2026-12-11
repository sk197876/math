(** Federer (1969), 5.2.10, p. 545: the calculus of radial functions
    x |-> phi(x . x) on R^m \ {0}, used for the computations of
    Lap r^lambda and Lap (log o r). Let Phi_0, Phi_1, Phi_2, ... be real
    functions on the positive axis with Phi_k' = Phi_(k+1). For
    F(x) = Phi_0(x . x) and x <> 0, with q = x . x,
      D_i F(x) = 2 x_i Phi_1(q),
      D_j (2 x_i Phi_1(q)) = 2 delta_ij Phi_1(q) + 4 x_i x_j Phi_2(q),
      Lap F(x) = 2 m Phi_1(q) + 4 q Phi_2(q),
    and F is of class infinity on R^m \ {0}. The derivatives are computed
    with the chain and product rules of 3.1.1 and 3.1.11, the class with
    the derivative sequences of 3.1.11, p. 220. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerProductLaws InnerNormInequalities EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP
  NormDifferentialUP NormDifferentialArithmetic NormDifferentialChain
  NormDifferentialLocal NormDifferentialLinear NormDifferentialScalarProduct
  NormHigherCurveDerivativeUP NormPartialDerivative NormClassOneUP
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  NormClassHigherUP ScalarDerivativeSequence EuclideanCoordinateMetric
  NormIteratedDirectionalUP LaplacianOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RadialProfile.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation ip := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation positive := (fun t : R => 0 < t).

(** Source for [inner_functional]: Federer 1.7.1, p. 28, supporting
    5.2.10, p. 545. The linear functional v |-> b . v. *)
Definition inner_functional (b : X) : Hom X R^o.
Proof.
apply: (@HomMap R X R^o (fun v => ip b v)).
apply/asboolP=> c x y.
change (ip b (c *: x + y) = c * ip b x + ip b y).
by rewrite (bilDr (inner_bilinear ipP)) (bilZr (inner_bilinear ipP)).
Defined.

(** Source for [inner_functionalE]: Federer 1.7.1, p. 28. *)
Lemma inner_functionalE b v : inner_functional b v = ip b v.
Proof. by []. Qed.

(** Source for [inner_functional_bounded]: Cauchy's inequality,
    Federer 1.7.1, p. 28. *)
Lemma inner_functional_bounded b :
  norm_bounded_linear N abs (inner_functional b).
Proof.
exists (N b); split; first exact: inner_norm_nonnegative.
by move=> v; rewrite inner_functionalE; exact: inner_cauchy.
Qed.

(** Source for [inner_basis_right]: Federer 1.7.1, p. 28: the
    coordinate x_i is the inner product of x with e_i. *)
Lemma inner_basis_right (x : X) (i : 'I_m) : ip x (e i) = x i.
Proof.
rewrite /euclidean_inner_product (bigD1 i) //= ffunE eqxx mulr1.
rewrite big1 ?addr0 // => j hj.
by rewrite ffunE (negbTE hj) mulr0.
Qed.

(** Source for [inner_basis_left]: Federer 1.7.1, p. 28. *)
Lemma inner_basis_left (x : X) (i : 'I_m) : ip (e i) x = x i.
Proof. by rewrite (inner_symmetric ipP) inner_basis_right. Qed.

(** Source for [inner_self_coordinates]: Federer 1.7.1, p. 28. *)
Lemma inner_self_coordinates (x : X) : ip x x = \sum_i x i ^+ 2.
Proof. by apply: eq_bigr=> i _; rewrite expr2. Qed.

(** Source for [punctured_interior]: R^m \ {0} is open; supporting
    Federer 5.2.10, p. 545. *)
Lemma punctured_interior (a : X) : a != 0 -> norm_domain_interior N punctured a.
Proof.
move=> ha; exists (N a); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hah.
have hE : h = - a by rewrite -[RHS]addr0 -hah addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

(** Source for [positive_interior]: the positive axis is open;
    supporting Federer 5.2.10, p. 545. *)
Lemma positive_interior (a : R) : 0 < a -> norm_domain_interior abs positive a.
Proof.
move=> ha; exists a; split=> // h hh.
have := ler_norm (- h); rewrite normrN=> hl.
change (0 < a + h); lra.
Qed.

(** Source for [radial_quadratic_differential]: Federer 3.1.1, p. 209,
    supporting 5.2.10, p. 545. The differential of x |-> x . x at a is
    v |-> 2 a . v. *)
Lemma radial_quadratic_differential (A : X -> Prop) (a : X) :
  norm_domain_interior N A a ->
  has_norm_differential N abs A (fun x : X => (ip x x : R^o)) a
    (2 *: inner_functional a).
Proof.
move=> hA; constructor=> //.
  by apply: norm_bounded_linear_scale;
    [exact: hR|exact: inner_functional_bounded].
move=> eps heps; exists eps; split=> // h _ hh.
rewrite hom_scaleE inner_functionalE.
change (`|ip (a + h) (a + h) - ip a a - 2 * ip a h| <= eps * N h).
have hE : ip (a + h) (a + h) - ip a a - 2 * ip a h = ip h h.
  by rewrite (inner_sum_square ipP); ring.
rewrite hE -(inner_norm_sqr ipP) ger0_norm ?sqr_ge0 // expr2.
by apply: ler_wpM2r; [exact: inner_norm_nonnegative|exact: ltW].
Qed.

(** Source for [radial_quadratic_smooth]: Federer 3.1.11, pp. 220-221,
    supporting 5.2.10, p. 545. The map x |-> x . x is of class infinity. *)
Lemma radial_quadratic_smooth (A : X -> Prop) :
  (forall x, A x -> norm_domain_interior N A x) ->
  norm_class_all_orders hN hR A (fun x : X => (ip x x : R^o)).
Proof.
move=> hA k.
have hB : norm_bounded_bilinear N N abs (fun x y : X => (ip x y : R^o)).
  split; first exact: (inner_bilinear ipP).
  exists 1; split; first exact: ler01.
  by move=> x y; rewrite mul1r; exact: inner_cauchy.
pose I : Hom X X := hom_of_linear idfun.
have hI : norm_class hN hN A I k.
  apply: norm_class_linear=> //.
  by exists 1; split; [exact: ler01|move=> v; rewrite hom_of_linearE mul1r].
have := norm_class_bilinear hR hB hI hI.
by apply: norm_class_domain_agreement=> x _; rewrite hom_of_linearE.
Qed.

Variable Phi : nat -> R -> R.
Hypothesis hPhi : forall k a, 0 < a -> exists L : Hom R^o R^o,
  has_norm_differential abs abs positive (Phi k) a L /\
  forall t, L t = t *: (Phi k.+1 a : R^o).

(** Source for [radial_profile_differential]: Federer 3.1.1, p. 209, the
    chain rule, supporting 5.2.10, p. 545. For a <> 0 the differential of
    x |-> Phi_k(x . x) at a is v |-> 2 (a . v) Phi_(k+1)(a . a). *)
Lemma radial_profile_differential k (a : X) : a != 0 ->
  exists L : Hom X R^o,
    has_norm_differential N abs punctured (fun x => (Phi k (ip x x) : R^o))
      a L /\
    forall v, L v = 2 * ip a v * Phi k.+1 (ip a a).
Proof.
move=> ha.
have hq : 0 < ip a a by rewrite (inner_positive ipP).
have [M [hM hMv]] := hPhi k hq.
have hQ := radial_quadratic_differential (A := setT) (a := a)
  (ex_intro _ 1 (conj ltr01 (fun _ _ => Logic.I))).
have hC := norm_differential_chain hN hR hR hQ hM.
exists (hom_comp M (2 *: inner_functional a)); split.
  apply: (norm_differential_restrict _ (punctured_interior ha) hC).
  by move=> x hx; split=> //; change (0 < ip x x); rewrite (inner_positive ipP).
move=> v; rewrite hom_compE hMv hom_scaleE inner_functionalE.
by change (2 * ip a v * Phi k.+1 (ip a a) = 2 * ip a v * Phi k.+1 (ip a a)).
Qed.

(** Source for [radial_profile_partial]: Federer 3.1.1, p. 211,
    supporting 5.2.10, p. 545. D_i Phi_k(x . x) = 2 x_i Phi_(k+1)(x . x). *)
Lemma radial_profile_partial k (i : 'I_m) (a : X) : a != 0 ->
  has_norm_partial_derivative abs (fun x => (Phi k (ip x x) : R^o)) a i
    (2 * a i * Phi k.+1 (ip a a)).
Proof.
move=> ha; have [L [hL hLv]] := radial_profile_differential k ha.
have hP := norm_differential_partial hN hR hL i.
by rewrite hLv inner_basis_right in hP.
Qed.

(** Source for [coordinate_functional]: Federer 1.7.1, p. 28: the
    linear functional v |-> c v_i. *)
Definition coordinate_functional (c : R) (i : 'I_m) : Hom X R^o :=
  c *: inner_functional (e i).

(** Source for [coordinate_functionalE]: Federer 1.7.1, p. 28. *)
Lemma coordinate_functionalE c i v : coordinate_functional c i v = c * v i.
Proof.
by rewrite /coordinate_functional hom_scaleE inner_functionalE
  inner_basis_left.
Qed.

(** Source for [radial_profile_gradient_differential]: Federer 3.1.1,
    p. 209, product rule, supporting 5.2.10, p. 545. For a <> 0 the
    differential of x |-> 2 x_i Phi_(k+1)(x . x) at a is
      v |-> 2 v_i Phi_(k+1)(a . a) + 4 a_i (a . v) Phi_(k+2)(a . a). *)
Lemma radial_profile_gradient_differential k (i : 'I_m) (a : X) : a != 0 ->
  exists L : Hom X R^o,
    has_norm_differential N abs punctured
      (fun x => (2 * x i * Phi k.+1 (ip x x) : R^o)) a L /\
    forall v, L v = 2 * v i * Phi k.+1 (ip a a)
      + 4 * a i * ip a v * Phi k.+2 (ip a a).
Proof.
move=> ha; have [M [hM hMv]] := radial_profile_differential k.+1 ha.
have hC : has_norm_differential N abs punctured (coordinate_functional 2 i) a
    (coordinate_functional 2 i).
  apply: (norm_differential_linear hN hR (punctured_interior ha)).
  by apply: norm_bounded_linear_scale;
    [exact: hR|exact: inner_functional_bounded].
have hP := norm_differential_scalar_product hN hR hC hM.
eexists; split.
  apply: (norm_differential_domain_agreement hN _ hP)=> x _.
  by rewrite coordinate_functionalE.
move=> v; rewrite /scalar_vector_product_linear_term hom_addE hom_compE.
rewrite (hom_scaleE _ M) hMv !coordinate_functionalE.
change ((2 * v i) * Phi k.+1 (ip a a)
  + (2 * a i) * (2 * ip a v * Phi k.+2 (ip a a))
  = 2 * v i * Phi k.+1 (ip a a) + 4 * a i * ip a v * Phi k.+2 (ip a a)).
ring.
Qed.

(** Source for [radial_profile_second_partial]: Federer 3.1.1, p. 211,
    supporting 5.2.10, p. 545.
      D_j (2 x_i Phi_(k+1)(x . x))
        = 2 delta_ij Phi_(k+1) + 4 x_i x_j Phi_(k+2). *)
Lemma radial_profile_second_partial k (i j : 'I_m) (a : X) : a != 0 ->
  has_norm_partial_derivative abs (fun x => (2 * x i * Phi k.+1 (ip x x) : R^o))
    a j (2 * (i == j)%:R * Phi k.+1 (ip a a)
      + 4 * a i * a j * Phi k.+2 (ip a a)).
Proof.
move=> ha; have [L [hL hLv]] := radial_profile_gradient_differential k i ha.
have hP := norm_differential_partial hN hR hL j.
have hE : e j i = (i == j)%:R by rewrite ffunE; case: ifP.
by rewrite hLv inner_basis_right hE in hP.
Qed.

(** Source for [radial_profile_scalar_smooth]: Federer 3.1.11, p. 220:
    a function with all successive derivatives on the positive axis is
    of class infinity there. *)
Lemma radial_profile_scalar_smooth k :
  norm_class_all_orders hR hR positive (Phi k).
Proof.
pose Psi j := Phi (k + j)%N.
have hPsi : forall j a, positive a -> exists L : Hom R^o R^o,
    has_norm_differential abs abs positive (Psi j) a L /\
    forall t, L t = t *: (Psi j.+1 a : R^o).
  by move=> j a ha; rewrite /Psi addnS; exact: hPhi.
have h := @scalar_derivative_sequence_class_infinity R R^o abs hR
  (fun j => @ContinuousMultilinear.space R j R^o R^o abs abs hR hR)
  (fun j => @ContinuousMultilinear.evaluation R j R^o R^o abs abs hR hR)
  (fun j => @ContinuousMultilinear.norm R j R^o R^o abs abs hR hR)
  (fun j => @ContinuousMultilinear.laws R j R^o R^o abs abs hR hR)
  positive Psi hPsi.
by move=> n; have := h n; rewrite /Psi addn0.
Qed.

(** Source for [radial_profile_smooth]: Federer 3.1.11, p. 220,
    composition of maps of class infinity, supporting 5.2.10, p. 545:
    x |-> Phi_k(x . x) is of class infinity on R^m \ {0}. *)
Lemma radial_profile_smooth k :
  norm_class_all_orders hN hR punctured (fun x => (Phi k (ip x x) : R^o)).
Proof.
move=> n.
have hQ := radial_quadratic_smooth (A := punctured) punctured_interior n.
apply: (norm_class_compose_on _ hQ (radial_profile_scalar_smooth k n)).
by move=> x hx; change (0 < ip x x); rewrite (inner_positive ipP).
Qed.

(** Source for [radial_profile_laplacian]: Federer 5.2.10, p. 545. For
    x <> 0 and q = x . x,
      Lap Phi_0(x . x) = 2 m Phi_1(q) + 4 q Phi_2(q). *)
Theorem radial_profile_laplacian :
  is_laplacian hR punctured (fun x => (Phi 0 (ip x x) : R^o))
    (fun x => 2 * m%:R * Phi 1 (ip x x) + 4 * ip x x * Phi 2 (ip x x)).
Proof.
apply: (laplacian_of_partials (Df := fun i x => 2 * x i * Phi 1 (ip x x))
  (p := fun i x => 2 * (i == i)%:R * Phi 1 (ip x x)
    + 4 * x i * x i * Phi 2 (ip x x))).
- exact: radial_profile_smooth 0 2.
- by move=> i x hx; exact: radial_profile_partial.
- by move=> i x hx; exact: radial_profile_second_partial.
move=> x _; rewrite big_split /=.
have h1 : \sum_(i < m) 2 * (i == i)%:R * Phi 1 (ip x x) =
    2 * m%:R * Phi 1 (ip x x).
  rewrite (eq_bigr (fun _ => 2 * Phi 1 (ip x x))); last first.
    by move=> i _; rewrite eqxx mulr1n mulr1.
  by rewrite sumr_const card_ord -mulr_natr; ring.
have h2 : \sum_(i < m) 4 * x i * x i * Phi 2 (ip x x) =
    4 * ip x x * Phi 2 (ip x x).
  rewrite -mulr_suml; congr (_ * _).
  by rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr=> i _;
    rewrite mulrA.
by rewrite h1 h2.
Qed.
End RadialProfile.
