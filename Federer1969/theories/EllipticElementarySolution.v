(** Federer (1969), 5.2.11, p. 548: the elementary solution
      E = c(m)^(-1) Lap^((m+1)/2) H        in case m is odd,
      E = c(m)^(-1) Lap^(m/2) H            in case m is even,
    associated with the strongly elliptic form Y = A, where c(m) is the
    constant of John's formulae, 5.2.10, p. 546. Since Lap^j H_v is the
    sum of the iterated partial derivatives
      D_(i_1) D_(i_1) ... D_(i_j) D_(i_j) H_v,
    E is defined from these partial derivatives of x |-> H_v(x), with v
    running through the standard basis of R^k:
      E(x)(y) = c(m)^(-1) sum_l (y . v_l)
                  sum_(i_1, ..., i_j) D_(i_1) D_(i_1) ... D_(i_j) D_(i_j)
                    H_(v_l)(x).
    The partial derivatives are those of 3.1.1, p. 211, chosen where
    they exist; on R^m ~ {0} they are the iterated directional
    derivatives of 3.1.11, p. 223, and they are of class infinity
    there. E depends only on A (and on the dimensions). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormIteratedDirectionalUP NormIteratedDirectionalLaws
  SphereIntegralOpenClass ProjectionBeta LaplacianConvolutionCritical
  SymmetricForms EllipticSystemForms EllipticSymbolOperator
  EllipticSymbolProfile EllipticSymbolInverse EllipticKernelProfile
  EllipticKernelH LaplacianOperator CoordinatePartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [john_constant]: the constant c(m) of John's formulae,
    Federer 5.2.10, p. 546:
      c(m) = (-1)^((m-1)/2) (m-1)! H^(m-1)(S^(m-1))^2 beta_1(m,1)
    for m odd, and
      c(m) = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1))^2
    for m even (as in LaplacianJohnFormulae.v). *)
Definition john_constant (R : realType) (m : nat) : R :=
  if pselect (odd m) is left hodd then
    (-1) ^+ (m.-1)./2 * (m.-1)`!%:R * sphere_mass R m ^+ 2
      * @projection_beta R m 1 (odd_gt0 hodd) 1%:E
  else
    (-1) ^+ (m - 2)./2 * 2 ^+ (m - 2) * ((m - 2)./2)`!%:R ^+ 2
      * sphere_mass R m ^+ 2.

(** Source for [elliptic_solution_order]: the exponent j of Lap^j in
    the definition of E, Federer 5.2.11, p. 548: (m+1)/2 for m odd and
    m/2 for m even. *)
Definition elliptic_solution_order (m : nat) : nat :=
  if odd m then (m.+1)./2 else m./2.

Section JohnConstant.
Variable R : realType.
Variable m : nat.

Lemma john_constant_odd (hodd : odd m) :
  john_constant R m =
    (-1) ^+ (m.-1)./2 * (m.-1)`!%:R * sphere_mass R m ^+ 2
      * @projection_beta R m 1 (odd_gt0 hodd) 1%:E.
Proof.
rewrite /john_constant; case: pselect=> [h|]; last by rewrite hodd.
by rewrite (bool_irrelevance h hodd).
Qed.

Lemma john_constant_even (hev : ~~ odd m) :
  john_constant R m =
    (-1) ^+ (m - 2)./2 * 2 ^+ (m - 2) * ((m - 2)./2)`!%:R ^+ 2
      * sphere_mass R m ^+ 2.
Proof.
by rewrite /john_constant; case: pselect=> // h; move: hev; rewrite h.
Qed.
End JohnConstant.

Section ElementarySolution.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation vb := (@coordinate_basis R k).
Variable A : S_m H R^o 2.

Local Notation j := (elliptic_solution_order m).
Local Notation W := (laplacian_words m j).
Local Notation P v w :=
  (coordinate_partials NY (elliptic_kernel A (odd m) v) w).

Let elliptic_solution_fun (x : X) (y : Y) : Y :=
  (john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
    \sum_(w <- W) P (vb l) w x.

Let elliptic_solution_linear (x : X) : linear (elliptic_solution_fun x).
Proof.
move=> a y z; rewrite /elliptic_solution_fun scalerA mulrC -scalerA.
rewrite -scalerDr; congr (_ *: _).
rewrite scaler_sumr -big_split; apply: eq_bigr=> l _ /=.
rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalerDl scalerA.
Qed.

(** Source for [elliptic_solution]: the elementary solution
    E : R^m ~ {0} -> Hom(R^k, R^k) associated with Y = A, Federer
    5.2.11, p. 548, E = c(m)^(-1) Lap^j H with j = (m+1)/2 for m odd and
    j = m/2 for m even. *)
Definition elliptic_solution (x : X) : Hom Y Y :=
  @HomMap R Y Y (elliptic_solution_fun x)
    (introT (asboolP _) (elliptic_solution_linear x)).

(** Source for [elliptic_solutionE]: Federer 5.2.11, p. 548, the
    formula for E(x)(y) through the partial derivatives of the H_v. *)
Lemma elliptic_solutionE (x : X) (y : Y) :
  elliptic_solution x y =
    (john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
      \sum_(w <- W) P (vb l) w x.
Proof. by []. Qed.

Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.

Let nonzero_point_interior (z : X) : z != 0 ->
  norm_domain_interior N punctured z.
Proof.
move=> hz; exists (N z); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hzh.
have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

(** Source for [elliptic_kernel_iterated_laplacian]: Federer 5.2.10,
    p. 545, and 5.2.11, p. 548: on R^m ~ {0}
      Lap^j H_v = sum_(i_1, ..., i_j) D_(i_1) D_(i_1) ... D_(i_j) D_(i_j) H_v.
*)
Lemma elliptic_kernel_iterated_laplacian (odd : bool) (v : Y) (i : nat) :
  is_iterated_laplacian hNY i punctured (elliptic_kernel A odd v)
    (fun x => \sum_(w <- laplacian_words m i)
      coordinate_partials NY (elliptic_kernel A odd v) w x).
Proof.
apply: (coordinate_partials_iterated_laplacian (hNY := hNY)
  nonzero_point_interior).
exact: federer_5_2_11_kernel_class hc odd v.
Qed.

Let solution_coefficient (y : Y) (l : 'I_k) : R :=
  (john_constant R m)^-1 * dotY y (vb l).

Let solution_expansion (y : Y) (x : X) :
  elliptic_solution x y = \sum_(l <- enum 'I_k) solution_coefficient y l *:
    \sum_(w <- W) 1 *: P (vb l) w x.
Proof.
rewrite elliptic_solutionE scaler_sumr big_enum /=; apply: eq_bigr=> l _.
rewrite scalerA; congr (_ *: _).
by apply: eq_bigr=> w _; rewrite scale1r.
Qed.

Let partials_smooth (v : Y) (w : seq 'I_m) :
  norm_class_all_orders hN hNY punctured (P v w).
Proof.
apply: coordinate_partials_smooth.
exact: federer_5_2_11_kernel_class hc (odd m) v.
Qed.

Let laplacian_sum_smooth (l : 'I_k) :
  norm_class_all_orders hN hNY punctured
    (fun x => \sum_(w <- W) 1 *: P (vb l) w x).
Proof.
apply: (coordinate_partials_combination_smooth (hNY := hNY)
  nonzero_point_interior).
by move=> w; exact: partials_smooth.
Qed.

(** Source for [elliptic_solution_smooth]: Federer 5.2.11, p. 548: for
    each y in R^k, x |-> E(x)(y) is of class infinity on R^m ~ {0}. *)
Lemma elliptic_solution_smooth (y : Y) :
  norm_class_all_orders hN hNY punctured (fun x => elliptic_solution x y).
Proof.
have -> : (fun x => elliptic_solution x y) = (fun x => \sum_(l <- enum 'I_k)
    solution_coefficient y l *: \sum_(w <- W) 1 *: P (vb l) w x).
  by apply: funext=> x; rewrite solution_expansion.
apply: (coordinate_partials_combination_smooth (hNY := hNY)
  nonzero_point_interior).
exact: laplacian_sum_smooth.
Qed.

(** Source for [elliptic_solution_partials]: Federer 5.2.11, p. 548, and
    3.1.11, p. 223: for x <> 0
      D_(i_1) ... D_(i_r) [E(.)(y)](x)
        = c(m)^(-1) sum_l (y . v_l) sum_w D_(i_1) ... D_(i_r) D_w H_(v_l)(x),
    the inner sum over the words w of Lap^j; in particular every
    derivative of E is a fixed linear combination of iterated partial
    derivatives of the maps H_(v_l). *)
Lemma elliptic_solution_partials (y : Y) (s : seq 'I_m) (x : X) :
  x != 0 ->
  coordinate_partials NY (fun z => elliptic_solution z y) s x =
    (john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
      \sum_(w <- W) P (vb l) (s ++ w) x.
Proof.
move=> hx.
have -> : (fun x => elliptic_solution x y) = (fun x => \sum_(l <- enum 'I_k)
    solution_coefficient y l *: \sum_(w <- W) 1 *: P (vb l) w x).
  by apply: funext=> z; rewrite solution_expansion.
rewrite (coordinate_partials_combination (hNY := hNY) nonzero_point_interior
    _ _ _ _ hx);
  last exact: laplacian_sum_smooth.
rewrite scaler_sumr big_enum /=; apply: eq_bigr=> l _.
rewrite (coordinate_partials_combination (hNY := hNY) nonzero_point_interior
    _ _ _ _ hx);
  last by move=> w; exact: partials_smooth.
rewrite /solution_coefficient -scalerA; congr (_ *: (_ *: _)).
by apply: eq_bigr=> w _; rewrite scale1r coordinate_partials_cat.
Qed.

(** Source for [federer_5_2_11_solution_directional]: Federer 5.2.11,
    p. 548, and 3.1.11, p. 223: for x <> 0 the iterated directional
    derivative of x |-> E(x)(y) in the directions e_(i_1), ..., e_(i_r)
    exists and equals
      c(m)^(-1) sum_l (y . v_l) sum_w D_(e_(i_1), ..., e_(i_r), w) H_(v_l)(x),
    each term being an iterated directional derivative of H_(v_l). *)
Theorem federer_5_2_11_solution_directional (y : Y) (s : seq 'I_m)
    (x : X) : x != 0 ->
  has_norm_iterated_directional NY punctured (fun z => elliptic_solution z y)
    [seq e i | i <- s] x
    ((john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
      \sum_(w <- W) P (vb l) (s ++ w) x) /\
  forall (l : 'I_k) (w : seq 'I_m),
    has_norm_iterated_directional NY punctured
      (elliptic_kernel A (odd m) (vb l)) [seq e i | i <- s ++ w] x
      (P (vb l) (s ++ w) x).
Proof.
move=> hx; split; last first.
  move=> l w; apply: (coordinate_partials_directional (hNY := hNY)
    nonzero_point_interior)=> //.
  exact: federer_5_2_11_kernel_class hc (odd m) (vb l).
rewrite -(elliptic_solution_partials y s hx).
apply: (coordinate_partials_directional (hNY := hNY)
  nonzero_point_interior)=> //.
exact: elliptic_solution_smooth.
Qed.

(** Source for [federer_5_2_11_solution_laplacian]: Federer 5.2.11,
    p. 548: E = c(m)^(-1) Lap^j H on R^m ~ {0}, that is
      E(.)(y) = Lap^j [c(m)^(-1) sum_l (y . v_l) H_(v_l)],
    with j = (m+1)/2 for m odd and j = m/2 for m even. *)
Theorem federer_5_2_11_solution_laplacian (y : Y) :
  is_iterated_laplacian hNY (elliptic_solution_order m) punctured
    (fun x => (john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
      elliptic_kernel A (odd m) (vb l) x)
    (fun x => elliptic_solution x y).
Proof.
have hF : norm_class_all_orders hN hNY punctured (fun x =>
    \sum_(l <- enum 'I_k) solution_coefficient y l *:
      elliptic_kernel A (odd m) (vb l) x).
  apply: (coordinate_partials_combination_smooth (hNY := hNY)
  nonzero_point_interior).
  by move=> l; exact: federer_5_2_11_kernel_class hc (odd m) (vb l).
have h := coordinate_partials_iterated_laplacian (hNY := hNY)
  nonzero_point_interior
  (elliptic_solution_order m) hF.
have -> : (fun x => (john_constant R m)^-1 *: \sum_(l < k) dotY y (vb l) *:
    elliptic_kernel A (odd m) (vb l) x) = (fun x =>
    \sum_(l <- enum 'I_k) solution_coefficient y l *:
      elliptic_kernel A (odd m) (vb l) x).
  apply: funext=> x; rewrite scaler_sumr big_enum /=.
  by apply: eq_bigr=> l _; rewrite scalerA.
apply: (iterated_laplacian_agree h)=> x hx.
have hFl (l : 'I_k) := federer_5_2_11_kernel_class hc (odd m) (vb l).
have hC w := coordinate_partials_combination (hNY := hNY)
  nonzero_point_interior (enum 'I_k) (solution_coefficient y) w
  (F := fun l => elliptic_kernel A (odd m) (vb l)) hFl hx.
rewrite (eq_bigr _ (fun w _ => hC w)) solution_expansion exchange_big /=.
apply: eq_bigr=> l _.
by rewrite scaler_sumr; apply: eq_bigr=> w _; rewrite scale1r.
Qed.
End ElementarySolution.
