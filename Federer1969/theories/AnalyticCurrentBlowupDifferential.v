(** Federer (1969), 4.3.18, p. 458. The map (t,x) ↦ tx is
    a submersion at positive time. This gives independence of
    the pulled-back defining differentials of the block. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates NormOpenDomainLaws NormFiniteLinearBound NormDifferentialLinear
  NormDifferentialScalarProduct EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanScalarCoordinateMaps AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupDifferential.
Variable R : realType.
Variable n : nat.
Local Notation m := (1+n)%N.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation P := (@euclidean_scalar_coordinate_map R m (lshift n (@ord0 0))).
Local Notation Q := (@euclidean_last_block_map R 1 n).
Local Notation Full := (@setT (X m)).

Local Lemma analytic_blowup_time_linearE w : P w = p w.
Proof. by rewrite /analytic_blowup_time /euclidean_one_project /euclidean_block_split ffunE. Qed.

Local Lemma analytic_blowup_space_linearE w : Q w = q w.
Proof. by []. Qed.

(** Source for [analytic_blowup_differential]: the derivative
    of h(t,x)=tx in the independence argument of Federer
    4.3.18, p. 458. Its value on (s,y) is sx+ty. *)
Definition analytic_blowup_differential (w : X m) : Hom (X m) (X n) :=
  @scalar_vector_product_linear_term R (X m) (X n) (p w) (q w) P Q.
Local Notation Dh := analytic_blowup_differential.

(** Source for [analytic_blowup_differentialE]: the values
    of the derivative in the block construction of 4.3.18, p. 458. *)
Lemma analytic_blowup_differentialE w v : Dh w v = p v *: q w + p w *: q v.
Proof.
rewrite /Dh /scalar_vector_product_linear_term hom_addE hom_scaleE hom_compE
  analytic_blowup_time_linearE analytic_blowup_space_linearE.
by [].
Qed.

(** Source for [analytic_blowup_has_differential]: the
    derivative used for the pulled-back equations in Federer
    4.3.18, p. 458, by the scalar-vector rule of 3.1.11, p. 221. *)
Lemma analytic_blowup_has_differential w :
  @has_norm_differential R (X m) (X n) (N m) (N n) Full h w (Dh w).
Proof.
have hW := @norm_full_domain_interior R (X m) (N m) w.
have hPL := @norm_differential_linear R (X m) R^o (N m) (fun z : R^o => `|z|)
  (hN m) (@scalar_absolute_value_norm R) Full w P hW (@euclidean_scalar_coordinate_bounded R m _).
have hBound := @norm_finite_linear_bounded R (X m) (X n) (N m) (N n)
  (hN m) (hN n) m (@coordinate_basis R m) (@coordinate_basisP R m) Q.
have hQL := @norm_differential_linear R (X m) (X n) (N m) (N n)
  (hN m) (hN n) Full w Q hW hBound.
have hp : (fun v => P v) = p := funext analytic_blowup_time_linearE.
have hq : (fun v => Q v) = q := funext analytic_blowup_space_linearE.
have hPL' : @has_norm_differential R (X m) R^o (N m) (fun z : R^o => `|z|) Full p w P.
  rewrite -hp; exact: hPL.
have hQL' : @has_norm_differential R (X m) (X n) (N m) (N n) Full q w Q.
  rewrite -hq; exact: hQL.
exact: (@norm_differential_scalar_product R (X m) (X n) (N m) (N n)
  (hN m) (hN n) Full p q w P Q hPL' hQL').
Qed.

(** Source for [analytic_blowup_differential_surjective]: the
    differential pulls independent defining covectors back to
    independent covectors at positive time, Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_differential_surjective w :
  p w != 0 -> forall y, exists v, Dh w v = y.
Proof.
move=> hw y; exists (J 0 ((p w)^-1 *: y)).
by rewrite analytic_blowup_differentialE analytic_blowup_pair_time analytic_blowup_pair_space
  scale0r add0r scalerA mulfV ?scale1r.
Qed.
End AnalyticCurrentBlowupDifferential.
