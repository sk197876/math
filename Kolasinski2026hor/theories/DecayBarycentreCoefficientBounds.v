(** Kolasiński, Lemma 9.19, equation (off-X-terms).
    The Hessian is within the ellipticity threshold of the
    Laplacian form. The segment identity and dG(0)=0 give
    linear growth of the comparison flux with the same bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms.
From MK2 Require Import Ellipticity ComparisonHessianRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreCoefficientBounds.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation W := (inner_metric_space IP).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).

Theorem mk2_9_19_barycentre_coefficient_bounds (dG : H -> Hom H R^o) (Hess : H -> A) (eps L : R) :
  0 <= eps < 1 -> 0 <= L -> dG 0 = 0 ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*N (z-z'))%:E)%E) ->
  (forall t, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential N (fun s : R^o => `|s|) setT (fun q => dG q t) z (D z)) /\
    forall z v, D z v = elliptic_form_value (Hess z) v t) ->
  (forall z, (op (Hess z) <= 2)%E) /\ forall z t, `|dG z t| <= 2*N z*N t.
Proof.
move=> /andP[eps0 eps1] L0 dG0 close hessian_lip derivative.
have cap z : (op (Hess z) <= (2:R)%:E)%E.
  have size := (@mk2_6_9_form_perturbation R m k (Hess z) eps eps0 eps1 (close z)).2.
  apply: le_trans size _; rewrite lee_fin.
  change (is_true (1+eps <= 1+1)).
  by rewrite lerD2l; exact: ltW eps1.
split; first exact cap.
have [B [_ [Bcap [_ segment]]]] := @mk2_6_14_borel_hessian_remainder R m k dG Hess 2 L
  (ler0n R 2) L0 cap hessian_lip derivative.
move=> z t.
have h := segment (0:W) (z:W) t.
rewrite dG0 hom_zeroE !subr0 in h.
have estimate := @elliptic_form_value_bound R H N hN _ 2 (Bcap (0:W,z:W)) t z.
by rewrite h mulrAC; exact estimate.
Qed.

End DecayBarycentreCoefficientBounds.
