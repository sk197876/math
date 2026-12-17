(** Federer (1969), 4.3.18, pp. 458–459. Contract the
    defining covectors of the time blowup with the time differential.
    Moving that differential first restricts every defining covector
    to the spatial injection and retains the original spatial orientation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanScalarCoordinateMaps EuclideanCoordinateForms AlternatingForms GradedComponents ExteriorAlgebra ExteriorGrading
  ExteriorMaps FiniteExteriorPowers ExteriorHomogeneousProducts InteriorOneDegree
  ExteriorMapNormContinuity ExteriorMapScaling AlternatingExtension AlternatingDual DualExterior
  OneFormPullbackIdentification OneFormIdentification OneFormLinear CovectorProductNaturality
  AlternatingPairing Bilinear LeftInteriorHom LeftCovectorContraction InteriorVanishing
  InteriorNaturality Convolution ExteriorDiagonal ConvolutionCommutativity
  CurrentCartesianVectorProduct CurrentCartesianCoordinateOrientation
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeOrientationAlgebra.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X j := (R_n R j).
Local Notation vol j := (component_val (e_lambda (@coordinate_basis R j) (ord_tuple j))).
Local Notation i0 := (lshift n (@ord0 0)).
Local Notation P := (@euclidean_scalar_coordinate_map R d i0).
Local Notation I := (hom_as_linear (@euclidean_last_injection_map R 1 n)).
Local Notation I0 := (hom_as_linear (@euclidean_first_injection_map R 1 n)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation form j k := (A_m (X j) R^o k).
Local Notation fh := form_homogeneous.
Local Notation cut j := (@left_interior_hom R h2 (X j)).
Local Notation cp j k b := (@one_forms_wedge R h2 (X j) R^o _ (scalar_bilinear R)
  (1:R^o) k (fun i => one_form (b i))).

Local Lemma blowup_time_coordinateE w : P w = p w.
Proof. by rewrite /analytic_blowup_time /euclidean_one_project /euclidean_block_split ffunE. Qed.

Local Lemma blowup_time_spatial_injection y : p (I y)=0 /\ q (I y)=y.
Proof.
split; last exact: euclidean_last_block_injectionK.
change (@euclidean_one_project R (@euclidean_first_block R 1 n
  (@euclidean_last_injection R 1 n y))=0).
by rewrite euclidean_first_block_last_injection /euclidean_one_project ffunE.
Qed.

(** Source for [analytic_blowup_time_volume_contraction]: the
    time-first product convention of Federer 4.3.18, p. 458.
    By 1.5.3, p. 23, the time covector contracts the full
    coordinate volume to the spatial volume. *)
Lemma analytic_blowup_time_volume_contraction :
  cut d (vol d) (fh (one_form P)) = exterior_algebra_map I (vol n).
Proof.
have eV := congr1 (fun z : exterior_power (X d) d => component_val z)
  (esym (@current_cartesian_coordinate_orientation R 1 n)).
change (vol d = wedge (exterior_algebra_map I0 (vol 1))
  (exterior_algebra_map I (vol n))) in eV.
have eTuple : ord_tuple 1 = [tuple (ord0 : 'I_1)].
  by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
have eFirst : exterior_algebra_map I0 (vol 1) =
    exterior_generator (@coordinate_basis R d i0).
  rewrite eTuple e_lambdaE /= exterior_word_cons exterior_word_nil wedge_unitr exterior_algebra_mapE.
  change (exterior_generator (@euclidean_first_injection_map R 1 n (@coordinate_basis R 1 ord0)) =
    exterior_generator (@coordinate_basis R d i0)).
  by rewrite current_cartesian_first_coordinate_basis.
rewrite eV eFirst left_covector_product.
have hp : one_hom (one_form P) (@coordinate_basis R d i0) = 1.
  by rewrite one_homE -/(euclidean_coordinate_form i0) euclidean_coordinate_form_dual eqxx.
have hVanish : cut d (exterior_algebra_map I (vol n)) (fh (one_form P))=0.
  apply: left_interior_map_vanishes.
  have hD : A_m_dual I (one_form P)=0.
    apply: one_form_pullback_zero=> y.
    by rewrite one_homE one_formE blowup_time_coordinateE (blowup_time_spatial_injection y).1.
  have ePull : (fh (A_m_dual I (one_form P)) : Hom (exterior_space (X n)) R^o) =
      hom_comp (fh (one_form P)) (hom_of_linear (exterior_algebra_map I)).
    apply: hom_ext=> x.
    by rewrite /A_m_dual homogeneous_formK homogeneous_precomposeE.
  by rewrite -ePull hD linear0.
by rewrite hp scale1r hVanish (bil0r (wedge_bilinear (X d))) subr0.
Qed.

Local Lemma blowup_time_contraction_swap k (a : form d k) (v : exterior_space (X d)) :
  cut d (cut d v (fh a)) (fh (one_form P)) =
    (-1:R)^+k *: cut d (cut d v (fh (one_form P))) (fh a).
Proof.
pose b := one_form P.
have hComm : convolution (scalar_bilinear R) (Psi h2 (X d)) (fh a) (fh b) =
    (-1:R)^+k *: convolution (scalar_bilinear R) (Psi h2 (X d)) (fh b) (fh a).
  apply: hom_ext=> x.
  rewrite hom_scaleE.
  have h := @convolution_anticommutative R (exterior_space (X d)) R^o
    (exterior_grading (X d)) (fun x y : R^o => x*y) (scalar_bilinear R)
    (@mulrC R) k 1 (fh a) (fh b) (Psi h2 (X d)) (@Psi_anticommutative R h2 (X d)) x.
  by rewrite muln1 in h.
rewrite -!left_interior_hom_associative hComm.
exact: (bilZr (@left_interior_hom_bilinear R h2 (X d))).
Qed.

Local Lemma blowup_spatial_covector_pullback k w (a : 'I_k -> Hom (X n) R^o) :
  A_m_dual I (cp d k (fun i => hom_comp (a i) (Dh w))) = (p w)^+k *: cp n k a.
Proof.
pose L := hom_as_linear (p w *: hom_of_linear (@linear_id R (X n))).
have hL y : L y = p w *: y.
  by rewrite /L hom_as_linearE hom_scaleE hom_of_linearE.
have ePull : A_m_dual I (cp d k (fun i => hom_comp (a i) (Dh w))) = A_m_dual L (cp n k a).
  rewrite !one_forms_wedge_natural; congr (one_forms_wedge _ _ _ _).
  apply: funext=> i; apply: one_hom_injective; apply: hom_ext=> y.
  rewrite !one_homE !A_m_dualE.
  have eI : map_tuple I [tuple y] = [tuple I y] by apply: val_inj.
  have eL : map_tuple L [tuple y] = [tuple L y] by apply: val_inj.
  have [hp hq] := blowup_time_spatial_injection y.
  rewrite eI eL !one_formE hom_compE analytic_blowup_differentialE hp scale0r add0r hq.
  by rewrite hL.
rewrite ePull; apply: pairing_ext=> z.
rewrite A_m_dual_pairing.
rewrite (@exterior_power_map_scale R (X n) (X n) (linear_id (X n)) L (p w) hL)
  exterior_power_map_identity.
by rewrite (bilZl (@pairing_bilinear R (X n) R^o k)) (bilZr (@pairing_bilinear R (X n) R^o k)).
Qed.

(** Source for [analytic_blowup_time_unnormalized]: the exterior
    coefficient computation before the time-slice image in Federer
    4.3.18, p. 459. The factor (-1)^k records moving the time
    covector past the k defining covectors of the analytic block. *)
Theorem analytic_blowup_time_unnormalized k w (a : 'I_k -> Hom (X n) R^o) :
  cut d (cut d (vol d) (fh (cp d k (fun i => hom_comp (a i) (Dh w))))) (fh (one_form P)) =
    ((-1:R)^+k * (p w)^+k) *: exterior_algebra_map I (cut n (vol n) (fh (cp n k a))).
Proof.
rewrite blowup_time_contraction_swap analytic_blowup_time_volume_contraction.
pose b := cp d k (fun i => hom_comp (a i) (Dh w)).
have ePull : (fh (A_m_dual I b) : Hom (exterior_space (X n)) R^o) =
    hom_comp (fh b) (hom_of_linear (exterior_algebra_map I)).
  apply: hom_ext=> x.
  by rewrite /A_m_dual homogeneous_formK homogeneous_precomposeE.
fold b.
rewrite -left_interior_hom_natural -ePull /b blowup_spatial_covector_pullback.
by rewrite linearZ (bilZr (@left_interior_hom_bilinear R h2 (X n))) linearZ scalerA.
Qed.
End AnalyticBlowupTimeOrientationAlgebra.
