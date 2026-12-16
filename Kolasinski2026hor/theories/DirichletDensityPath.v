(** MK2, Lemma 6.11, p. 18. The signed density of the
    coefficient path is the Laplace density plus t times the
    density of the coefficient difference. The same coefficient
    differential representatives are used for every parameter. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EllipticSymbolOperator FiniteCoordinates SymmetricForms EllipticEnergyComparison.
From MK2 Require Import EllipticCoordinates Ellipticity CoefficientPath WeakEllipticFlux WeakFluxDivergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletDensityPath.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Form := (S_m H R^o 2).
Local Notation Hess := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation Change := ('I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o).
Local Notation e := (@coordinate_basis R m).
Local Notation standard := (@mk2_6_5_laplacian_form R m k).
Local Notation c A i j a b := (@elliptic_coefficient R m k A i j a b).
Local Notation prod A G W B i j a b x :=
  (c (A x) i j a b*W i a b x + B i j a b x (e i)*G x (e a) b).
Local Notation q A G W B := (@mk2_6_11_weak_flux_partial R m k A G W B).
Local Notation S Q := (@mk2_6_11_weak_flux_density R m k Q).

Theorem mk2_6_11_signed_density_path_affine (A : X -> Form) (G : X -> H)
    (W : Hess) (DA : Change) t x :
  S (q (@mk2_6_11_path_coefficient R m k A t) G W
       (fun i j a b y => t*:DA i j a b y)) x =
  S (q (fun _ => standard) G W (fun _ _ _ _ _ => 0)) x +
    t*:S (q (fun y => A y-standard) G W DA) x.
Proof.
apply/ffunP=> j.
rewrite /mk2_6_11_weak_flux_density !ffunE.
change ((\sum_(i < m) q (@mk2_6_11_path_coefficient R m k A t) G W
      (fun i j a b y => t*:DA i j a b y) i j x) =
  (\sum_(i < m) q (fun _ => standard) G W (fun _ _ _ _ _ => 0) i j x)+
    t*(\sum_(i < m) q (fun y => A y-standard) G W DA i j x)).
rewrite mulr_sumr -big_split.
apply: eq_bigr=> i _.
rewrite /mk2_6_11_weak_flux_partial mulr_sumr -big_split.
apply: eq_bigr=> a _.
rewrite mulr_sumr -big_split.
apply: eq_bigr=> b _.
change (prod (@mk2_6_11_path_coefficient R m k A t) G W (fun i j a b y => t*:DA i j a b y) i j a b x =
  prod (fun _ => standard) G W (fun _ _ _ _ _ => (0 : Hom X R^o)) i j a b x +
  t*prod (fun y => A y-standard) G W DA i j a b x).
rewrite mk2_6_11_path_entry hom_zeroE hom_scaleE /=.
change ((c standard i j a b + t*(c (A x) i j a b-c standard i j a b))*W i a b x +
    (t*DA i j a b x (e i))*G x (e a) b =
    c standard i j a b*W i a b x+0*G x (e a) b +
    t*(c (A x-standard) i j a b*W i a b x+DA i j a b x (e i)*G x (e a) b)).
rewrite /elliptic_coefficient elliptic_form_value_sub.
ring.
Qed.

Theorem mk2_6_11_signed_density_linear_jets (A : X -> Form) (DA : Change)
    (G H0 : X -> H) (W Z : Hess) t x :
  S (q A (fun y => t*:G y+H0 y) (fun i l j y => t*W i l j y+Z i l j y) DA) x =
  t*:S (q A G W DA) x + S (q A H0 Z DA) x.
Proof.
apply/ffunP=> j.
rewrite /mk2_6_11_weak_flux_density !ffunE.
change ((\sum_(i < m) q A (fun y => t*:G y+H0 y)
      (fun i l j y => t*W i l j y+Z i l j y) DA i j x) =
    t*(\sum_(i < m) q A G W DA i j x)+(\sum_(i < m) q A H0 Z DA i j x)).
rewrite mulr_sumr -big_split.
apply: eq_bigr=> i _.
rewrite /mk2_6_11_weak_flux_partial mulr_sumr -big_split.
apply: eq_bigr=> a _.
rewrite mulr_sumr -big_split.
apply: eq_bigr=> b _.
change (prod A (fun y => t*:G y+H0 y) (fun i l j y => t*W i l j y+Z i l j y) DA i j a b x =
  t*prod A G W DA i j a b x+prod A H0 Z DA i j a b x).
rewrite hom_addE hom_scaleE !ffunE.
change (t *: G x (e a) b) with (t * G x (e a) b).
ring.
Qed.
End DirichletDensityPath.
