(** Federer (1969), 5.2.7, pp. 541–542: the logarithmic polynomial
    part and the positively homogeneous part of a kernel. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import RealNormUP RealPower RealPowerNaturalHausdorff
  RealExponentialSealed RealExponentialLaws HomogeneousPolynomialFunctions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EssentialHomogeneity.
Variable R : realType.
Variables X V : lmodType R.
Variable N : X -> R.

(** Source for [kernel_logarithmic_polynomial]: Federer 5.2.7,
    p. 541, opening definition. Either the logarithmic part vanishes,
    or its coefficient is a homogeneous polynomial of the stated degree. *)
Definition kernel_logarithmic_polynomial (degree : R) (P : X -> V) : Prop :=
  (P =1 fun _ => 0) \/
  exists d : nat, degree = d%:R /\ is_homogeneous_polynomial d P.

(** Source for [kernel_positively_homogeneous]: Federer 5.2.7, p. 541.
    On the punctured space the homogeneous part scales by t^degree
    for positive t. *)
Definition kernel_positively_homogeneous (degree : R) (Q : X -> V) : Prop :=
  forall x t, x != 0 -> 0 < t -> Q (t *: x) = real_power t degree *: Q x.

(** Source for [is_essentially_homogeneous_kernel]: Federer 5.2.7,
    p. 541, first display. The kernel is the sum of its logarithmic
    polynomial part and a positively homogeneous part. The displayed
    identity leaves its total representative's value at zero free. *)
Definition is_essentially_homogeneous_kernel (degree : R) (K : X -> V) : Prop :=
  exists P Q : X -> V,
    kernel_logarithmic_polynomial degree P /\
    kernel_positively_homogeneous degree Q /\
    forall x, x != 0 -> K x = RealExponential.logarithm (N x) *: P x + Q x.

(** Source for [kernel_logarithmic_polynomial_scaling]: Federer 5.2.7,
    p. 541. In either case the coefficient of the logarithm scales by
    the degree of the kernel under positive dilations, by 1.10.4. *)
Lemma kernel_logarithmic_polynomial_scaling degree (P : X -> V) :
  kernel_logarithmic_polynomial degree P ->
  forall t x, 0 < t -> P (t *: x) = real_power t degree *: P x.
Proof.
move=> [hP|[d [hd [phi hP]]]] t x ht.
- by rewrite !hP scaler0.
by rewrite hd !hP sform_polynomial_scale_argument real_power_natural_exponent // ltW.
Qed.

Hypothesis hN : is_real_norm N.

(** Source for [kernel_positive_dilation_nonzero]: Federer 5.2.7, p. 541.
    Positive dilations preserve the punctured domain of the representation. *)
Lemma kernel_positive_dilation_nonzero (x : X) (t : R) :
  x != 0 -> 0 < t -> t *: x != 0.
Proof.
move=> hx ht.
have hxN : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
rewrite -(@real_norm_positive R X N hN.1 hN.2) (real_seminorm_scale hN.1)
  (gtr0_norm ht).
exact: mulr_gt0 ht hxN.
Qed.

(** Source for [essentially_homogeneous_kernel_dilation]: Federer 5.2.7,
    pp. 541–542. Dilating the kernel adds the logarithm of the dilation
    to the logarithmic factor. This is the scaling identity used when
    taking derivatives of the representation. *)
Lemma essentially_homogeneous_kernel_dilation (degree : R) (K P Q : X -> V) :
  kernel_logarithmic_polynomial degree P ->
  kernel_positively_homogeneous degree Q ->
  (forall x, x != 0 -> K x = RealExponential.logarithm (N x) *: P x + Q x) ->
  forall t x, 0 < t -> x != 0 ->
  K (t *: x) = real_power t degree *: (K x + RealExponential.logarithm t *: P x).
Proof.
move=> hP hQ hK t x ht hx.
have hxN : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
have htx := kernel_positive_dilation_nonzero hx ht.
pose a := real_power t degree.
pose b := RealExponential.logarithm t.
pose c := RealExponential.logarithm (N x).
rewrite (hK _ htx) (hQ x t hx ht) (kernel_logarithmic_polynomial_scaling hP x ht)
  (real_seminorm_scale hN.1) (gtr0_norm ht) real_logarithm_product //
  (hK _ hx).
change ((b+c) *: (a *: P x) + a *: Q x = a *: ((c *: P x + Q x) + b *: P x)).
rewrite scalerDl !scalerDr !scalerA [b*a]mulrC [c*a]mulrC.
by rewrite (addrC ((a*b) *: P x) ((a*c) *: P x)) addrAC.
Qed.

(** Source for [essentially_homogeneous_kernel_of_dilation]: Federer
    5.2.7, pp. 541–542. Subtracting the logarithmic polynomial term from
    the dilation law gives the homogeneous remainder of the definition. *)
Lemma essentially_homogeneous_kernel_of_dilation (degree : R) (K P : X -> V) :
  kernel_logarithmic_polynomial degree P ->
  (forall t x, 0 < t -> x != 0 ->
     K (t *: x) = real_power t degree *: (K x + RealExponential.logarithm t *: P x)) ->
  is_essentially_homogeneous_kernel degree K.
Proof.
move=> hP hK.
pose Q x := K x - RealExponential.logarithm (N x) *: P x.
exists P, Q; split=> //; split; last by move=>x _; rewrite /Q addrCA subrr addr0.
move=> x t hx ht.
have hxN : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
rewrite /Q hK // (kernel_logarithmic_polynomial_scaling hP x ht)
  (real_seminorm_scale hN.1) (gtr0_norm ht) real_logarithm_product //.
pose a := real_power t degree.
pose b := RealExponential.logarithm t.
pose c := RealExponential.logarithm (N x).
change (a *: (K x + b *: P x) - (b+c) *: (a *: P x) = a *: (K x - c *: P x)).
have hComm : (b+c) *: (a *: P x) = a *: ((b+c) *: P x)
  by rewrite !scalerA mulrC.
by rewrite hComm -scalerBr scalerDl opprD addrA addrK.
Qed.

End EssentialHomogeneity.
