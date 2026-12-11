(** Hajłasz (2000), proof of Theorem 12, p. 238: if a Lipschitzian map
    phi agrees with f on a set F, then the differential of phi equals
    the weak differential of f at almost all points of F, so that
    J_n phi = J f almost everywhere on F (blueprint, Lemma 6.2). The
    proof uses Rademacher's theorem, Federer (1969), 3.1.6,
    pp. 216–217, the weak derivatives of Lipschitzian functions,
    Gilbarg and Trudinger (2001), section 7.3, p. 151, and their
    Lemma 7.7, p. 152. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional NormedCurveDerivativeUP
  HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanCoordinateTopology LipschitzUP Rademacher JacobianUP Jacobian
  EuclideanLinearJacobian EuclideanJacobianMeasurable PartialFunctionUP
  ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevVectorMaps SobolevLipschitzProduct SobolevPositivePart
  PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Hajlasz2000 Require Import HajlaszBallMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [hajlasz_coordinate_le_norm]: |y_j| <= |y| for y in
    R^m, Federer 1.7.1, p. 28. *)
Lemma hajlasz_coordinate_le_norm (R : realType) (m : nat) (y : R_n R m)
    (j : 'I_m) :
  `|y j| <= inner_norm (@euclidean_inner_productP R m) y.
Proof.
have h0 := inner_norm_nonnegative (@euclidean_inner_productP R m) y.
have hsq : `|y j| ^+ 2 <= inner_norm (@euclidean_inner_productP R m) y ^+ 2.
  rewrite inner_norm_sqr /euclidean_inner_product (bigD1 j) //=.
  rewrite -normrX ger0_norm ?sqr_ge0 // expr2 lerDl.
  by apply: sumr_ge0=> i _; rewrite -expr2 sqr_ge0.
have hn := normr_ge0 (y j).
nra.
Qed.

Section JacobianAgreement.
Variables (R : realType) (n m : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hY := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable hU : forall x : XT, setT x -> norm_domain_interior NX setT x.
Variables (f : X -> Y) (Df : X -> Hom X Y).
Hypothesis hf : has_vector_weak_differential hU f Df.

(** Source for [hajlasz_restrict_almost]: a property holding
    almost everywhere with respect to Leb restricted to A holds at
    almost all points of A, Federer 2.1.2, p. 54. *)
Lemma hajlasz_restrict_almost (A P : set T) :
  measure_almost_everywhere (measure_restrict Leb A) P ->
  measure_almost_everywhere Leb [set x | A x -> P x].
Proof.
rewrite /measure_almost_everywhere /measure_restrict=> h.
have -> : ~` [set x | A x -> P x] = A `&` ~` P; last exact: h.
apply/seteqP; split=> x /=; last by move=> [hA hP] hAP; exact: hP (hAP hA).
move=> hx; split; last by move=> hP; apply: hx.
by apply: contrapT=> hA; apply: hx=> hA'; exfalso; exact: hA hA'.
Qed.

(** Source for [hajlasz_directional_coordinate]: the partial
    derivative D_i phi_j(x) of the j-th coordinate of phi is the j-th
    coordinate of D phi(x)(e_i), by the directional limits of Federer
    3.1.1, p. 209, and their uniqueness, 2.9.22, p. 167. *)
Lemma hajlasz_directional_coordinate (phi : X -> Y) (A : X -> Prop)
    (x : X) (L : Hom X Y) (D : Hom X R^o) (i : 'I_n) (j : 'I_m) :
  has_norm_differential NX NY setT phi x L ->
  has_norm_differential NX (fun z : R^o => `|z|) A
    (fun z => (phi z j : R^o)) x D ->
  D (ex i) = L (ex i) j.
Proof.
move=> hL hD.
have hl := norm_differential_directional_limit GX GY hL (ex i).
have hd := norm_differential_directional_limit GX GS hD (ex i).
apply: (punctured_norm_limit_unique GS hd)=> e he.
have [d [hd0 h]] := hl e he; exists d; split=> // t ht.
apply: (le_lt_trans _ (h t ht)).
have h' := hajlasz_coordinate_le_norm
  (t^-1 *: (phi (x+t *: ex i)-phi x)-L (ex i)) j.
by rewrite !ffunE in h'.
Qed.

(** Source for [hajlasz_agreement_ball]: Lemma 6.2 of the blueprint
    on the ball U(0,k+1): if phi is Lipschitzian and phi|F = f|F, then
    D_i f_j(x) = D phi(x)(e_i)_j at almost all x of F ∩ U(0,k+1), by
    Gilbarg and Trudinger (2001), section 7.3, p. 151, and Lemma 7.7,
    p. 152, applied to f_j - phi_j. *)
Lemma hajlasz_agreement_ball (F : set T) (phi : T -> TY) (k : nat)
    (i : 'I_n) (j : 'I_m) :
  is_metric_lipschitz setT phi -> (forall x, F x -> phi x = f x) ->
  measure_almost_everywhere Leb [set x : T |
    hajlasz_ball (0 : T) k.+1%:R x -> F x ->
    forall L : Hom X Y, has_norm_differential NX NY setT phi x L ->
      Df x (ex i) j = L (ex i) j].
Proof.
move=> [M [hM [_ hMb]]] hfphi.
have hr : 0 < k.+1%:R :> R by rewrite ltr0n.
pose Bk := hajlasz_ball (0 : T) k.+1%:R.
have hBi : forall x : X, Bk x -> norm_domain_interior NX Bk x :=
  fun x hx => gt_ball_norm_domain_interior hx.
pose a := fun x : X => (phi x j : R^o).
have hlip x y : `|a x-a y| <= M*NX (x-y).
  have h := hMb x y Logic.I Logic.I; rewrite !inner_metric_distanceE in h.
  apply: le_trans h.
  have h' := hajlasz_coordinate_le_norm (phi x-phi y : TY) j.
  by rewrite !ffunE in h'.
have hbnd x : Bk x -> `|a x| <= `|a 0|+M*k.+1%:R.
  move=> hx; have h := hlip x 0; rewrite subr0 in h.
  have hx' : NX x < k.+1%:R by have := hx; rewrite /Bk /hajlasz_ball /= subr0.
  have h1 := ler_normD (a x-a 0) (a 0); rewrite subrK in h1.
  apply: le_trans h1 _; rewrite addrC lerD2l.
  apply: le_trans h _; apply: ler_wpM2l; [exact: ltW|exact: ltW].
have hB0 : 0 <= `|a 0|+M*k.+1%:R.
  by apply: addr_ge0; [exact: normr_ge0|apply: mulr_ge0; exact: ltW].
have h12 : (1 : R) < 2 by lra.
have [b [_ [_ [_ [hae hWb]]]]] :=
  gt_7_3_lipschitz_classical_first_weak_derivative hBi
    (hajlasz_ball_lebesgue_measurable (0 : T) k.+1%:R) i h12
    (ltW (hajlasz_ball_mass_positive n hr))
    (hajlasz_ball_measure (0 : T) hr) hB0 (ltW hM) hbnd
    (fun x y _ _ => hlip x y).
have hu := giusti_10_3_weak_derivative_restrict hBi (fun _ _ => Logic.I)
  (hf i j).
have hna := gt_7_6_weak_derivative_affine (-1) 0 hWb.
have h77 := gt_7_7_derivative_zero_level 0 (weak_derivative_add hu hna).
have h1 := hajlasz_restrict_almost h77.
have h2 := hajlasz_restrict_almost hae.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb h1 h2)).
move=> x [hx77 hxd] hBx hFx L hL.
have [_ [D [hD hbD]]] := hxd hBx.
rewrite -(hajlasz_directional_coordinate i hL hD) -hbD.
have e : vector_coordinate_function f j x+(-1*a x+0) = 0.
  by rewrite /vector_coordinate_function /a hfphi // addr0 mulN1r subrr.
have := hx77 hBx e.
rewrite /vector_weak_partial mulN1r=> /eqP; rewrite subr_eq0=> /eqP.
by [].
Qed.

(** Source for [hajlasz_jacobian_agreement]: blueprint, Lemma 6.2;
    Hajłasz (2000), proof of Theorem 12, p. 238. If phi is
    Lipschitzian and phi|F = f|F, then phi is differentiable and
    D phi(x) = Df(x), hence J_n phi(x) = J f(x), at almost all x of F;
    by Rademacher's theorem, Federer 3.1.6, pp. 216–217, and
    [hajlasz_agreement_ball] for the balls U(0,k+1). *)
Theorem hajlasz_jacobian_agreement (F : set T) (phi : T -> TY) :
  is_metric_lipschitz setT phi -> (forall x, F x -> phi x = f x) ->
  measure_almost_everywhere Leb [set x : T | F x ->
    partial_function_graph (extended_euclidean_jacobian phi) x
      (euclidean_linear_jacobian n (Df x))%:E].
Proof.
move=> hphi hfphi.
have hR := federer_3_1_6 hphi.
pose P (q : nat * 'I_n * 'I_m) := [set x : T |
  hajlasz_ball (0 : T) q.1.1.+1%:R x -> F x ->
  forall L : Hom X Y, has_norm_differential NX NY setT phi x L ->
    Df x (ex q.1.2) q.2 = L (ex q.1.2) q.2].
have hall : measure_almost_everywhere Leb (\bigcap_(q in setT) P q).
  apply: (measure_almost_everywhere_countable hLeb (countableP _)).
  by move=> [[k i] j] _; exact: hajlasz_agreement_ball.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hR hall)).
move=> x [[L hL] hx] hFx.
pose k := Num.bound (NX x).
have hk : hajlasz_ball (0 : T) k.+1%:R x.
  rewrite /hajlasz_ball /= subr0.
  apply: (lt_le_trans (archi_boundP (inner_norm_nonnegative hX x))).
  by rewrite ler_nat.
have hLD : L = Df x.
  apply: hom_ext=> v.
  rewrite -(euclidean_coordinate_expansion v) !linear_sum.
  apply: eq_bigr=> i _; rewrite !linearZ; congr (_ *: _).
  apply/ffunP=> j; apply: esym.
  exact: (hx (k, i, j) Logic.I hk hFx L hL).
exists (euclidean_linear_jacobian n (Df x)); split=> //.
by apply/euclidean_jacobian_graph; exists L; split=> //; rewrite hLD.
Qed.
End JacobianAgreement.
