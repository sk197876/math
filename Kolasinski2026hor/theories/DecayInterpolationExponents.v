(** Kolasiński, Lemma 9.22, eq:ip:k and eq:ip:v.
    Substitute the exponents and the exceptional-set
    volume lambda s^m in Menne's Lemma 6.3. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity
  RealPowerNaturalHausdorff RealPowerPositiveBaseIterate RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayInterpolationExponents.
Variables (R : realType) (m : nat).
Local Notation dim := (m%:R : R).
Definition mk2_9_22_gradient_exponent := 2*dim/(2+dim).
Local Notation zeta := mk2_9_22_gradient_exponent.

Lemma mk2_9_22_gradient_exponent_inverse :
  (0 < m)%N -> zeta^-1 = 1/2 + dim^-1.
Proof.
move=> mp.
have dim0 : 0 < dim by rewrite ltr0n.
have denominator0 : 0 < 2+dim := addr_gt0 (ltr0n R 2) dim0.
rewrite /mk2_9_22_gradient_exponent; field.
by rewrite ?(gt_eqF dim0) ?(gt_eqF denominator0) ?pnatr_eq0.
Qed.

Lemma mk2_9_22_gradient_exponent_subcritical :
  (2 < m)%N -> 1 < zeta < 2.
Proof.
move=> dim_gt.
have dim2 : (2:R) < dim by rewrite ltr_nat.
have dim0 := lt_trans (ltr0n R 2) dim2.
have den0 : 0 < 2+dim := addr_gt0 (ltr0n R 2) dim0.
apply/andP; split.
- rewrite /mk2_9_22_gradient_exponent ltr_pdivlMr // mul1r mulr_natl mulr2n ltrD2r.
  exact: dim2.
by rewrite /mk2_9_22_gradient_exponent ltr_pdivrMr // ltr_pM2l ?ltr0n // ltrDr ltr0n.
Qed.

Lemma mk2_9_22_gradient_exponent_dimension_two :
  m = 2%N -> zeta = 1.
Proof.
move=> em; rewrite /mk2_9_22_gradient_exponent em.
have -> : 2*(2%:R:R) = 2+2%:R by ring.
by rewrite divff ?gt_eqF // addr_gt0 ?ltr0n.
Qed.

Theorem mk2_9_22_interpolation_exponents (s lambda : R) :
  (2 <= m)%N -> 0 < s -> 0 < lambda ->
  1 <= zeta <= 2 /\ zeta < dim /\ dim*zeta/(dim-zeta) = 2 /\
  real_power (lambda*s^+m) (zeta^-1-(2:R)^-1) = s*real_power lambda dim^-1 /\
  real_power (lambda*s^+m) ((2:R)^-1-1) =
    real_power lambda (-(1/2))*real_power s (-(dim/2)).
Proof.
move=> dim2 s0 lambda0.
have two0 := @ltr0n R 2.
have dim_ge : (2:R) <= dim by rewrite ler_nat.
have dim0 := lt_le_trans two0 dim_ge.
have den0 : 0 < 2+dim := addr_gt0 two0 dim0.
have low : 1 <= zeta.
  rewrite /mk2_9_22_gradient_exponent ler_pdivlMr // mul1r mulr_natl mulr2n lerD2r.
  exact dim_ge.
have high : zeta <= 2.
  rewrite /mk2_9_22_gradient_exponent ler_pdivrMr // ler_pM2l // lerDr.
  exact: ltW two0.
have zdim : zeta < dim.
  rewrite /mk2_9_22_gradient_exponent ltr_pdivrMr // (mulrC 2 dim) ltr_pM2l // ltrDl.
  exact dim0.
have gap0 : 0 < dim-zeta by rewrite subr_gt0.
have q_value : dim*zeta/(dim-zeta) = 2.
  have identity : dim*zeta = 2*(dim-zeta).
    rewrite /mk2_9_22_gradient_exponent; field; by rewrite gt_eqF.
  by rewrite identity -mulrA mulfV ?gt_eqF // mulr1.
have exponent : zeta^-1-(2:R)^-1 = dim^-1.
  have m0 : (0 < m)%N by move: dim0; rewrite ltr0n.
  rewrite mk2_9_22_gradient_exponent_inverse //; ring.
have power_root : real_power (s^+m) dim^-1 = s.
  by rewrite -real_power_natural_exponent ?ltW // real_power_root_cancel ?ltW.
have s_pow0 : 0 <= s^+m := exprn_ge0 _ (ltW s0).
split; first by rewrite low high.
split; first exact zdim.
split; first exact q_value.
split.
- by rewrite exponent (@real_power_product R lambda (s^+m) dim^-1 (ltW lambda0) s_pow0) power_root mulrC.
have half : ((2:R)^-1-1) = -(1/2).
  have halves : (1/2:R)+1/2 = 1 by rewrite -splitr.
  by rewrite div1r in halves *; lra.
rewrite half (@real_power_product R lambda (s^+m) (-(1/2)) (ltW lambda0) s_pow0)
  -(@real_power_natural_exponent R s m (ltW s0))
  real_power_positive_base_iterate //.
have identity : dim*(- (1/2)) = - (dim/2) by ring.
by rewrite identity.
Qed.

Theorem mk2_9_22_normalise_menne_interpolation (s lambda G H Delta value gradient lower : R) :
  (2 <= m)%N -> 0 < s -> 0 < lambda -> G <= Delta -> H <= Delta ->
  0 <= gradient -> 0 <= lower ->
  value <= G*real_power (lambda*s^+m) (zeta^-1-(2:R)^-1)*gradient +
    H*real_power (lambda*s^+m) ((2:R)^-1-1)*lower ->
  real_power s (-((dim+2)/2))*value <=
    Delta*(real_power lambda dim^-1*(real_power s (-(dim/2))*gradient) +
      real_power lambda (-(1/2))*(real_power s (-dim-1)*lower)).
Proof.
move=> dim2 s0 lambda0 G_Delta H_Delta grad0 lower0 raw.
have [_ [_ [_ [gradient_scale lower_scale]]]] := mk2_9_22_interpolation_exponents dim2 s0 lambda0.
rewrite gradient_scale lower_scale in raw.
pose scale := real_power s (-((dim+2)/2)).
have half_dim : (dim+2)/2 = dim/2+1.
  by rewrite mulrDl divff ?pnatr_eq0.
have grad_scale : scale*s = real_power s (-(dim/2)).
  have exponent : -((dim+2)/2)+1 = -(dim/2) by rewrite half_dim opprD subrK.
  have eq := @real_power_add_exponents_positive R s (-((dim+2)/2)) 1 s0.
  rewrite exponent (real_power_one_exponent (ltW s0)) in eq.
  exact: esym eq.
have value_scale : scale*real_power s (-(dim/2)) = real_power s (-dim-1).
  have exponent : -((dim+2)/2) + -(dim/2) = -dim-1.
    have eq : -(dim/2+1) + -(dim/2) = -((dim/2)+(dim/2))-1 by ring.
    by rewrite half_dim eq -splitr.
  have eq := @real_power_add_exponents_positive R s (-((dim+2)/2)) (-(dim/2)) s0.
  by rewrite exponent in eq; exact: esym eq.
have scaled := ler_wpM2l (real_power_nonnegative s (-((dim+2)/2))) raw.
have same : scale*(G*(s*real_power lambda dim^-1)*gradient+
    H*(real_power lambda (-(1/2))*real_power s (-(dim/2)))*lower) =
    G*(real_power lambda dim^-1*(real_power s (-(dim/2))*gradient))+
    H*(real_power lambda (-(1/2))*(real_power s (-dim-1)*lower)).
  have regroup : scale*(G*(s*real_power lambda dim^-1)*gradient+
      H*(real_power lambda (-(1/2))*real_power s (-(dim/2)))*lower) =
      G*(real_power lambda dim^-1*((scale*s)*gradient))+
      H*(real_power lambda (-(1/2))*((scale*real_power s (-(dim/2)))*lower)) by ring.
  by rewrite regroup grad_scale value_scale.
rewrite same in scaled; apply: le_trans scaled _; rewrite mulrDr.
apply: lerD; apply: ler_wpM2r.
- exact: (mulr_ge0 (real_power_nonnegative _ _) (mulr_ge0 (real_power_nonnegative _ _) grad0)).
- exact: G_Delta.
- exact: (mulr_ge0 (real_power_nonnegative _ _) (mulr_ge0 (real_power_nonnegative _ _) lower0)).
exact: H_Delta.
Qed.

End DecayInterpolationExponents.
