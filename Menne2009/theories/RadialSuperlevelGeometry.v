(** Menne (2009), proof of 2.5 by the variant of Allard 8.3, p. 256.
    The superlevel function is the negative distance from the
    centre. Its gradient has unit norm away from the centre, so
    the boundary term in Allard 4.10(1) is bounded by the shell mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormDifferential InnerNormInequalities InnerProductUP InnerProductLaws Bilinear HilbertFormCompactness
  Hom TensorUP RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialArithmetic InnerNormalizationSmooth
  NormRegularity NormRegularityOperations NormClassOneNormalization
  LaplacianRadialPower RealPower DifferentialGradientUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialSuperlevelGeometry.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation O := [set x : E | (x != 0)].

Lemma menne2009_2_5_radial_smooth :
  norm_class_all_orders hN hR O (fun x => (-N x : R^o)).
Proof.
have power := @federer_5_2_10_power_smooth R n (1:R).
have plain : norm_class_all_orders hN hR O (fun x => (N x : R^o)).
  move=> k; apply: (norm_class_domain_agreement _ (power k))=> x _.
  by rewrite (real_power_one_exponent (inner_norm_nonnegative IP x)).
move=> k; have scaled := norm_class_scale (-1) (plain k).
by apply: (norm_class_domain_agreement _ scaled)=> x _; rewrite scaleN1r.
Qed.

Variable a : E.
Local Notation A := [set x : E | x != a].
Local Notation negative_radius := (fun x : E => (-N (x-a) : R^o)).
Local Notation D x := ((-1:R) *: inner_norm_gradient IP (x-a)).
Local Notation g x := (-(N (x-a))^-1 *: (x-a)).

Lemma menne2009_2_5_radial_smooth_at_centre :
  norm_class_all_orders hN hR A negative_radius.
Proof.
have inside x : A x -> norm_domain_interior N A x.
  move=> hx; exists (N (x-a)); split.
  - by rewrite inner_norm_gt0 subr_eq0.
  - move=> w hw; apply/eqP=> centre.
    have wE : w = -(x-a) by rewrite opprB -centre addrAC subrr add0r.
    by move: hw; rewrite wE inner_normN ltxx.
pose I := hom_of_linear (linear_id E).
have bound : norm_bounded_linear N N I.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite hom_of_linearE mul1r.
move=> k.
have linear_class := @norm_class_linear R E E N N hN hN A I k inside bound.
have constant_class := @norm_class_constant R E E N N hN hN A (-a) k inside.
have shifted : norm_class hN hN A (fun x => x-a) k.
  apply: (norm_class_domain_agreement _ (norm_class_add linear_class constant_class)).
  by move=> x _; rewrite hom_of_linearE.
have radial := @inner_norm_nonzero_norm_class R E E N hN _ IP A (fun x => x-a) k shifted
  (fun x hx => ltac:(by rewrite subr_eq0)).
have negative := norm_class_scale (-1) radial.
by apply: (norm_class_domain_agreement _ negative)=> x _; rewrite scaleN1r.
Qed.

Theorem menne2009_2_5_radial_derivative (x : E) :
  a != x ->
  has_norm_differential N abs setT negative_radius x (D x) /\
  is_differential_gradient ip (D x) (g x) /\ N (g x) = 1.
Proof.
move=> ax.
have nz : x-a != 0 by rewrite subr_eq0 eq_sym.
have norm0 : 0 < N (x-a) by rewrite inner_norm_gt0.
have centered := inner_norm_differential IP nz.
have centre_identity : -a+x = x-a by rewrite addrC.
have shifted := @norm_differential_translate R E R^o N abs setT (fun z => (N z : R^o))
  (-a) x 0 (inner_norm_gradient IP (x-a)) (ltac:(by rewrite centre_identity)).
have plain : has_norm_differential N abs setT (fun z => (N (z-a) : R^o)) x
    (inner_norm_gradient IP (x-a)).
  apply: (norm_differential_domain_agreement hN _ shifted).
  by move=> z _; rewrite subr0 [(-a)+z]addrC.
have negative := norm_differential_scale hN hR (-1) plain.
split.
- apply: (norm_differential_domain_agreement hN _ negative).
  by move=> z _; rewrite scaleN1r.
- split.
  + move=> v; rewrite hom_scaleE scaleN1r /inner_norm_gradient (bilZr (inner_bilinear IP)).
    change (-((N (x-a))^-1*ip (x-a) v) = -(N (x-a))^-1*ip v (x-a)).
    by rewrite -mulNr euclidean_inner_symmetric.
  + by rewrite inner_normZ normrN ger0_norm ?invr_ge0 ?ltW // mulVf ?gt_eqF.
Qed.

End RadialSuperlevelGeometry.
