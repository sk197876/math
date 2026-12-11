(** Federer (1969), 5.2.11(b), p. 548: for v in R^k the function
      H_v(x) = int_{O*(m,1)} G[xi(x)] S_xi^(-1)(v) dH^(m-1) xi
    for 0 <> x in R^m, where O*(m,1) is the unit sphere of the first
    symmetric power of R^m (each xi is represented by the unit vector
    u with xi(x) = x . u) and G is the function of p. 548
    ([elliptic_kernel_profile]). By 5.2.9, H_v is of class infinity on
    R^m ~ {0} and essentially homogeneous of degree 3 (m odd) or 2
    (m even); moreover H_v(-x) = H_v(x). Federer's H(x) is the linear
    map [v |-> H_v(x)]. The inverse S_xi^(-1) is chosen once and for
    all ([elliptic_symbol_inv]); it is the inverse of S_xi whenever
    Y is strongly elliptic and xi <> 0, and then depends smoothly
    on xi (EllipticSymbolInverse.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates LinearBasis RealNormUP NormMetric NormRegularity
  NormRegularityOperations HausdorffMeasure PartialFunctionUP
  PartialFunctionBasic MeasureVectorIntegralUP RealPower
  RealExponentialSealed EssentialHomogeneityUP SphereIntegralProfile
  SphereIntegralKernel SphereIntegralFinite TotalVectorIntegralArithmetic
  SymmetricForms
  EllipticSystemForms EllipticSymbolOperator EllipticKernelProfile
  EllipticSymbolInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelH.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Ym := (real_norm_metric_space hNY).
Local Notation Hm := (@hausdorff_measure R (inner_metric_space hX) (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).
Variable A : S_m H R^o 2.
Local Notation S := (elliptic_symbol A).

(** Source for [elliptic_symbol_inv]: Federer 5.2.11, p. 548, the
    map S_xi^(-1), chosen as an inverse of S_xi whenever one exists
    (and 0 otherwise). *)
Definition elliptic_symbol_inv (u : X) : Hom Y Y :=
  if pselect (exists g : Hom Y Y,
    (forall y, g (S u y) = y) /\ (forall y, S u (g y) = y))
  is left h then projT1 (cid h) else 0.

(** Source for [elliptic_kernel]: Federer 5.2.11, p. 548, the
    function H_v; [odd] is the parity of m. *)
Definition elliptic_kernel (odd : bool) (v : Y) (x : X) : Y :=
  sphere_kernel hNY (elliptic_kernel_profile odd 0)
    (fun u => elliptic_symbol_inv u v) x.

(** Source for [elliptic_kernel_exponent]: Federer 5.2.11, p. 548,
    G(s) = |s|^lambda (alpha + beta log|s|) with lambda = 3,
    alpha = 1/6, beta = 0 (m odd) and lambda = 2, alpha = -3/4,
    beta = 1/2 (m even). *)
Definition elliptic_kernel_exponent (odd : bool) : R := if odd then 3 else 2.

Lemma elliptic_kernel_profile_form (odd : bool) (s : R) : s != 0 ->
  elliptic_kernel_profile odd 0 s =
    real_power `|s| (elliptic_kernel_exponent odd) *
    ((if odd then 6^-1 else - (3 / 4)) + (if odd then 0 else 2^-1) * log `|s|).
Proof.
move=> _; case: odd.
  by rewrite federer_5_2_11_kernel_odd.
by rewrite federer_5_2_11_kernel_even.
Qed.

Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.

(** Source for [elliptic_symbol_inverse_spec]: Federer 5.2.11,
    p. 547: S_xi^(-1) inverts S_xi for xi <> 0. *)
Lemma elliptic_symbol_inverse_spec (u : X) : u != 0 ->
  (forall y, elliptic_symbol_inv u (S u y) = y) /\
  (forall y, S u (elliptic_symbol_inv u y) = y).
Proof.
move=> hu; rewrite /elliptic_symbol_inv; case: pselect=> [h|hn].
  by case: cid.
by case: hn; exact: (elliptic_symbol_inverse hc hu).
Qed.

(** Source for [elliptic_symbol_inverse_class]: Federer 5.2.11,
    p. 548: [xi |-> S_xi^(-1)(v)] is of class infinity on
    R^m ~ {0}. *)
Lemma elliptic_symbol_inverse_class (v : Y) :
  norm_class_all_orders hN hNY punctured (fun u => elliptic_symbol_inv u v).
Proof.
have [T [hT hTc]] := federer_5_2_11_symbol_inverse hc.
move=> j; apply: (norm_class_domain_agreement _ (hTc v j))=> u hu.
have [h1 _] := elliptic_symbol_inverse_spec hu.
have [_ h2] := hT u hu v.
by rewrite -[in RHS]h2 h1.
Qed.

(** Source for [elliptic_kernel_exponent_gt]: -1 < lambda in 5.2.9,
    p. 545. *)
Lemma elliptic_kernel_exponent_gt (odd : bool) :
  -1 < elliptic_kernel_exponent odd.
Proof. by case: odd; rewrite /elliptic_kernel_exponent; lra. Qed.

(** Source for [federer_5_2_11_kernel_integral]: Federer 5.2.11, p. 548:
    H_v(x) = int_{O*(m,1)} G[xi(x)] S_xi^(-1)(v) dH^(m-1) xi for
    x <> 0, the integral existing by 5.2.9, p. 545. *)
Theorem federer_5_2_11_kernel_integral (odd : bool) (v : Y) (x : X) :
  x != 0 -> is_measure_vector_integral Hm
    (partial_function_total (fun u =>
      ((if pselect (N u = 1) then
        elliptic_kernel_profile odd 0 (dotX x u) *: elliptic_symbol_inv u v
        else 0) : Ym)))
    (elliptic_kernel odd v x).
Proof.
move=> hx.
have [K [_ hK]] := federer_5_2_9_finite (coordinate_basisP _ k)
  (elliptic_kernel_exponent_gt odd) (elliptic_kernel_profile_form odd)
  (elliptic_symbol_inverse_class v).
have hI := hK x hx.
by rewrite /elliptic_kernel (sphere_kernelE hI).
Qed.

(** Source for [federer_5_2_11_kernel_class]: Federer 5.2.11, p. 548:
    H_v is of class infinity on R^m ~ {0}, by 5.2.9, p. 545. *)
Theorem federer_5_2_11_kernel_class (odd : bool) (v : Y) :
  norm_class_all_orders hN hNY punctured (elliptic_kernel odd v).
Proof.
have [K [hKc hK]] := federer_5_2_9_finite (coordinate_basisP _ k)
  (elliptic_kernel_exponent_gt odd) (elliptic_kernel_profile_form odd)
  (elliptic_symbol_inverse_class v).
move=> j; apply: (norm_class_domain_agreement _ (hKc j))=> x hx.
by rewrite /elliptic_kernel (sphere_kernelE (hK x hx)).
Qed.

(** Source for [federer_5_2_11_kernel_homogeneous]: Federer 5.2.11,
    p. 548: H_v is essentially homogeneous of degree 3 if m is odd and
    of degree 2 if m is even, by the last sentence of 5.2.9, p. 545. *)
Theorem federer_5_2_11_kernel_homogeneous (odd : bool) (v : Y) :
  is_essentially_homogeneous_kernel N (elliptic_kernel_exponent odd)
    (elliptic_kernel odd v).
Proof.
apply: (federer_5_2_9_homogeneous_finite (coordinate_basisP _ k)
  (elliptic_kernel_exponent_gt odd) (elliptic_kernel_profile_form odd)
  (elliptic_symbol_inverse_class v)).
- case: odd; [by left|right].
  by exists 1%:Z; rewrite /elliptic_kernel_exponent mulr1.
- move=> x hx; exact: federer_5_2_11_kernel_integral.
Qed.
(** Source for [federer_5_2_11_kernel_odd_homogeneous]: Federer 5.2.11,
    p. 548: for m odd, H is homogeneous of degree 3,
    H_v(t x) = t^3 H_v(x) for 0 < t, since G(t s) = t^3 G(s). *)
Theorem federer_5_2_11_kernel_odd_homogeneous (v : Y) (x : X) (t : R) :
  x != 0 -> 0 < t ->
  elliptic_kernel true v (t *: x) = t ^+ 3 *: elliptic_kernel true v x.
Proof.
move=> hx ht.
have hI := federer_5_2_11_kernel_integral true v hx.
have hS := @total_vector_integral_scale R _ Y NY hNY Hm
  (@hausdorff_measure_is_measure R (inner_metric_space hX) (m - 1)) _ _
  (t ^+ 3) hI.
rewrite /elliptic_kernel; apply: sphere_kernelE.
move: hS; congr (is_measure_vector_integral _ (partial_function_total _) _).
apply: funext=> u; rewrite /sphere_kernel_integrand /=.
case: pselect=> hu; last by rewrite scaler0.
rewrite scalerA; congr (_ *: _).
rewrite (bilZl (inner_bilinear hX)) /= normrM (gtr0_norm ht) exprMn.
by rewrite mulrCA.
Qed.
End KernelH.

Section KernelSymmetry.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hNY := (inner_norm_real_norm hY).

(** Source for [elliptic_kernel_profile_even]: G(-s) = G(s),
    Federer 5.2.11, p. 548. *)
Lemma elliptic_kernel_profile_even (odd : bool) (s : R) :
  elliptic_kernel_profile odd 0 (- s) = elliptic_kernel_profile odd 0 s.
Proof. by case: odd; rewrite /= normrN // sqrrN. Qed.

(** Source for [federer_5_2_11_kernel_symmetric]: Federer 5.2.11,
    p. 548: H(-x) = H(x). *)
Theorem federer_5_2_11_kernel_symmetric (A : S_m H R^o 2) (odd : bool)
    (v : Y) (x : X) :
  elliptic_kernel A odd v (- x) = elliptic_kernel A odd v x.
Proof.
have hI : sphere_kernel_integrand (elliptic_kernel_profile odd 0)
    (fun u => elliptic_symbol_inv A u v) (- x) =
  sphere_kernel_integrand (elliptic_kernel_profile odd 0)
    (fun u => elliptic_symbol_inv A u v) x.
  apply: funext=> u; rewrite /sphere_kernel_integrand; case: pselect=> // hu.
  have hd : euclidean_inner_product (- x) u = - euclidean_inner_product x u.
    rewrite -scaleN1r (bilZl (inner_bilinear (@euclidean_inner_productP R m))).
    by change (-1 * euclidean_inner_product x u =
      - euclidean_inner_product x u);
      rewrite mulN1r.
  by rewrite hd elliptic_kernel_profile_even.
by rewrite /elliptic_kernel /sphere_kernel hI.
Qed.
End KernelSymmetry.
