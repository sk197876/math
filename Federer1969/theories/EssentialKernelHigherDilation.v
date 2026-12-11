(** Federer (1969), 5.2.7, p. 542: differentiation of dilations
    on the punctured domain at every order. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialLocal NormDifferentialChain
  NormAffineDilationDifferentials ContinuousMultilinearUP ContinuousMultilinearNorm
  NormHigherDifferentialUP NormHigherDifferentialFields EssentialHomogeneityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [essential_kernel_punctured_interior]: Federer 5.2.7,
    pp. 541–542, the punctured domain of a smooth kernel is open.
    The ball of radius equal to the norm of its centre misses zero. *)
Lemma essential_kernel_punctured_interior (R : realType) (X : lmodType R)
    (N : X -> R) (hN : is_real_norm N) (x : X) :
  x != 0 -> norm_domain_interior N (fun y => is_true (y != 0)) x.
Proof.
move=> hx.
have hPos : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
exists (N x); split=> // h hh.
apply/eqP=> hSum.
have hE : h = -x.
  move: (congr1 (fun y : X => y-x) hSum).
  by rewrite [x+h]addrC addrK sub0r.
by rewrite hE (real_seminorm_negate hN.1) ltxx in hh.
Qed.

Section PuncturedDilation.
Variable R : realType.
Variables X Y : lmodType R.
Variables (N : X -> R) (NY : Y -> R).
Hypotheses (hN : is_real_norm N) (hNY : is_real_norm NY).
Variable Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space N NY (@ev i) (@ZN i).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Variable f : X -> Y.
Variable c : R.
Hypothesis hc : 0 < c.

(** Source for [essential_kernel_higher_differential_dilation]: Federer
    5.2.7, p. 542, every derivative of an essentially homogeneous
    kernel is again essentially homogeneous. Under positive dilation
    the argument transformation contributes one factor per derivative,
    with the exact punctured domain retained at each step. *)
Theorem essential_kernel_higher_differential_dilation k (D : X -> Z k) :
  (forall x, punctured x -> has_norm_higher_differential N ev ZN punctured f k x (D x)) ->
  forall x, punctured x -> has_norm_higher_differential N ev ZN punctured
    (fun y=>f (c *: y)) k x (c^+k *: D (c *: x)).
Proof.
elim: k D=>[D hD x hx|k ih D hD x hx].
- have hcx := @kernel_positive_dilation_nonzero R X N hN x c hx hc.
  split; first exact hx.
  by rewrite expr0 scale1r; exact: (hD (c *: x) hcx).2.
- have [P hP] := norm_higher_differential_field_previous hN hNY hZ hD.
  have hPrevious := ih P hP.
  have hcx := @kernel_positive_dilation_nonzero R X N hN x c hx hc.
  have [L [hL hLe]] := norm_higher_differential_field_step_elim hN hP (hD (c *: x) hcx).
  have hNk := continuous_multilinear_norm_is_norm hNY (@hZ k).
  pose M := c *: hom_of_linear (linear_id X).
  have hDilation : has_norm_differential N N (fun _=>True) (fun y=>c *: y) x M.
    apply: (@norm_differential_domain_agreement R X X N N hN (fun _=>True)
      (fun y=>c *: y+0) _ x M _ (norm_affine_dilation_differential hN c 0 x)).
    by move=>y _; rewrite addr0.
  have hChain := norm_differential_chain hN hN hNk hDilation hL.
  have hRestrict := norm_differential_restrict
    (fun z (hz : punctured z)=>conj I (@kernel_positive_dilation_nonzero R X N hN z c hz hc))
    (essential_kernel_punctured_interior hN hx) hChain.
  have hScaled := norm_differential_scale hN hNk (c^+k) hRestrict.
  apply: (norm_higher_differential_field_step hN hNY hZ hPrevious hScaled).
  move=>u v.
  rewrite hom_scaleE hom_compE /M hom_scaleE hom_of_linearE /= !linearZ.
  have := hLe u v; rewrite /= => ->.
  by rewrite scalerA exprS mulrC.
Qed.
End PuncturedDilation.
