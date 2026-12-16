(** MK2, Lemma 6.11, p. 18. The coefficient of the continuation
    path is Upsilon + t(A - Upsilon), with the original form-norm
    and Lipschitz bounds on its coordinate entries. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals constructive_ereal ereal classical_sets ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  FiniteCoordinates InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP
  CoordinateProjection SphereIntegralParametric
  LocalUniquenessExample NormDifferentialUP CriticalLocalDerivativeBound
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EllipticEnergyComparison.
From MK2 Require Import Ellipticity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CoefficientPath.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation B := (S_m H R^o 2).
Local Notation standard := (@mk2_6_5_laplacian_form R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (e i) (v j)).
Local Notation coeff := (@elliptic_coefficient R m k).
Local Notation norm := (symmetric_operator_norm GH.1 (fun t : R^o => (`|t|)%R)).
Variable A : X -> B.

Definition mk2_6_11_path_coefficient (t : R) x : B := standard + t*: (A x-standard).

Lemma mk2_6_11_path_entry t x i j a b :
  coeff (mk2_6_11_path_coefficient t x) i j a b =
    coeff standard i j a b+t*coeff (A x-standard) i j a b.
Proof.
by rewrite /mk2_6_11_path_coefficient /elliptic_coefficient /elliptic_form_value
  sform_addE sform_scaleE.
Qed.

Local Lemma rank_one_coordinate_unit i j : NH (r1 i j) = 1.
Proof.
rewrite euclidean_unit_rank_one_norm; first exact: coordinate_basis_inner_norm.
by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx.
Qed.

Local Lemma coordinate_form_bound (F : B) d i j a b :
  (norm F <= d%:E)%E -> `|coeff F i j a b| <= d.
Proof.
move=> hd.
have h := @elliptic_form_value_bound R H NH GH F d hd (r1 i j) (r1 a b).
by rewrite !rank_one_coordinate_unit !mulr1 in h.
Qed.

Theorem mk2_6_11_path_entry_perturbation_bound (t : R) x (epsilon : R) :
  0 <= t <= 1 -> (norm (A x-standard)%R <= epsilon%:E)%E ->
  forall i j a b,
  `|coeff (mk2_6_11_path_coefficient t x) i j a b - coeff standard i j a b| <= epsilon.
Proof.
move/andP=> [ht ht1] hA i j a b.
have hE := @coordinate_form_bound (A x-standard) epsilon i j a b hA.
rewrite mk2_6_11_path_entry.
have eC : coeff standard i j a b+t*coeff (A x-standard) i j a b-coeff standard i j a b =
    t*coeff (A x-standard) i j a b by ring.
rewrite eC normrM (ger0_norm ht).
have hT := ler_wpM2r (normr_ge0 (coeff (A x-standard) i j a b)) ht1.
by rewrite mul1r in hT; exact: le_trans hT hE.
Qed.

Theorem mk2_6_11_path_entry_lipschitz_bound (t : R) x y (Lambda : R) :
  0 <= t <= 1 -> (norm (A x-A y)%R <= (Lambda*NX (x-y))%R%:E)%E ->
  forall i j a b,
  `|coeff (mk2_6_11_path_coefficient t x) i j a b -
    coeff (mk2_6_11_path_coefficient t y) i j a b| <= Lambda*NX (x-y).
Proof.
move/andP=> [ht ht1] hA i j a b.
have he : coeff (mk2_6_11_path_coefficient t x) i j a b -
    coeff (mk2_6_11_path_coefficient t y) i j a b =
    t*coeff (A x-A y) i j a b.
  rewrite !mk2_6_11_path_entry /elliptic_coefficient !elliptic_form_value_sub.
  ring.
rewrite he normrM (ger0_norm ht).
apply: le_trans (ler_wpM2r (normr_ge0 _) ht1) _.
rewrite mul1r.
exact: (@coordinate_form_bound (A x-A y) (Lambda*NX (x-y)) i j a b hA).
Qed.

Theorem mk2_6_11_path_entry_differential_bound
    (U : set X) (t Lambda : R) x (i : 'I_m) (j : 'I_k) (a : 'I_m) (b : 'I_k)
    (P : Hom X R^o) :
  0 <= t <= 1 ->
  (forall y z, U y -> U z -> (norm (A y-A z)%R <= (Lambda*NX (y-z))%R%:E)%E) ->
  has_norm_differential NX (fun u : R^o => `|u|) U
    (fun z => coeff (mk2_6_11_path_coefficient t z) i j a b) x P ->
  `|P (e i)| <= Lambda.
Proof.
move=> ht hLip hP.
have hB y z hy hz := @mk2_6_11_path_entry_lipschitz_bound t y z Lambda ht
  (@hLip y z hy hz) i j a b.
have h := @critical_local_lipschitz_differential_bound R X R^o NX
  (fun u : R^o => `|u|) (inner_norm_real_norm hX) (scalar_absolute_value_norm R) U U
  (fun z => coeff (mk2_6_11_path_coefficient t z) i j a b) x P Lambda hP
  (norm_differential_interior hP) hB (e i).
by rewrite coordinate_basis_inner_norm mulr1 in h.
Qed.
End CoefficientPath.
