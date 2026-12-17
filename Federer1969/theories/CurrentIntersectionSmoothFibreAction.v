(** Federer (1969), 4.3.20, p. 461. The transformed test
    gives the original compact-test action of each shifted
    diagonal image. Its parameter action is smooth because
    it is the actual Cartesian slice test of 4.1.8, p. 360. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap ExteriorGrading
  FiniteCoordinates FiniteExteriorPowers AlternatingForms AlternatingPairing AlternatingDual
  ScalarCoefficients AlternatingProduct SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentContraction
  CurrentTestFormProduct CurrentTestValueLaws CurrentCartesianDomain CurrentCartesianSliceUP
  CurrentCartesianSliceSealed CurrentCartesianSliceTestSealed CurrentCartesianSliceTestPairing
  CurrentCartesianProductAction CurrentAmbientCartesianProduct EuclideanFundamentalCurrent
  CurrentIntersectionMaps CurrentIntersectionSmoothFibreMaps CurrentIntersectionSmoothPullback
  CurrentIntersectionSmoothTests CurrentIntersectionProductTests CurrentIntersectionProductVolume.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothFibreAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j d : nat.
Local Notation M := (n+n)%N.
Local Notation k := (j+d)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation E i a := (@current_smooth_space R h2 i (U i) (hU i) a).
Local Notation EV i a := (@current_smooth_value R h2 i (U i) (hU i) a).
Local Notation DT i a := (@current_test_space R h2 i (U i) (hU i) a).
Local Notation TV i a := (@current_test_value R h2 i (U i) (hU i) a).
Local Notation Ev i a := (@current_value R h2 i (U i) (hU i) a).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation AB := (@euclidean_cartesian_set R n n (U n) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R n n (U n) (U n) (hU n) (hU n)).
Local Notation J := (@euclidean_block_join R n n).
Local Notation H := (@current_intersection_substitution_map R n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Top := (@euclidean_fundamental_current R h2 n).
Local Notation translate z p := (@current_intersection_translated_form R h2 n j z p).

(** Source for [current_intersection_smooth_fibre]: the
    current inside the sign in the every-z formula of
    Federer 4.3.20, p. 461. It uses the original contraction
    of 4.1.7, p. 355, and original diagonal pushforward. *)
Definition current_intersection_smooth_fibre (S : C n k) (psi : E n j) (z : X n) : C M d :=
  @current_intersection_shifted_image R h2 n d z
    (@current_contraction R h2 n j d (U n) (hU n) (translate z psi) S).

Variables (S : C n k) (psi : E n j) (rho : DT M d) (tau : DT M d).
Hypothesis hTau : forall w, TV M d tau w = A_m_dual (hom_as_linear H) (TV M d rho (H w)).

(** Source for [current_intersection_smooth_fibre_action]:
    the last iterated integral in Federer 4.3.20, p. 461,
    through the original compact parameter test phi_S
    of Federer 4.1.8, p. 360. *)
Theorem current_intersection_smooth_fibre_action (theta : E n n) :
  exists v : DT n n,
    (forall z, pairing top (TV n n v z) =
      pairing top (EV n n theta z) * Ev M d (current_intersection_smooth_fibre S psi z) rho) /\
    Ev M (k+n)%N (Prod k n S Top) (@current_intersection_changed_test R h2 n j d psi tau theta) =
      Ev n n Top v.
Proof.
pose beta := @current_intersection_changed_test R h2 n j d psi tau theta.
have [beta0 [hValue hBeta]] := @current_intersection_product_domain_test R h2 n AB (U M)
  (@current_cartesian_full_domain R n n) hAB (hU M) (k+n)%N beta.
exists (@CartesianSlice.value R h2 n n k n (U n) (U n) (hU n) (hU n) S beta0); split.
  move=> z.
  rewrite (@CartesianSlice.laws R h2 n n k n (U n) (U n) (hU n) (hU n) S beta0 z Logic.I top).
  have [sig [hSig hPush]] := @current_intersection_shifted_image_test R h2 n d z rho.
  pose a := pairing top (EV n n theta z).
  pose sig0 := @CartesianSliceTest.value R h2 n n (U n) (U n) (hU n) (hU n) k n z Logic.I top beta0.
  pose sig1 := @current_test_form_product R h2 n j d (U n) (hU n) (translate z psi) sig.
  have eSig : sig0 = a*:sig1.
    apply: (smooth_test_values_extensional (@current_smooth_space_laws R h2 n (U n) (hU n) k))=> x _.
    change (TV n k sig0 x = TV n k (a*:sig1) x).
    apply: pairing_ext=> xi.
    rewrite /sig0 (@current_cartesian_slice_test_pairing R h2 n n k n (U n) (U n) (hU n) (hU n)
      z Logic.I top beta0 x Logic.I xi) -hValue /beta.
    rewrite (@current_intersection_changed_test_values R h2 n j d psi rho tau hTau theta)
      (@current_intersection_product_volume_pairing R h2 n k).
    have eq : q (J (x,z)) = z by change ((euclidean_block_split (J (x,z))).2 = z); rewrite euclidean_block_joinK.
    rewrite eq (@current_intersection_changed_test_horizontal R h2 n j d psi rho x z).
    rewrite current_test_scale_value (bilZr (@pairing_bilinear R (X n) R^o k))
      /sig1 current_test_form_product_values // hSig.
    by rewrite (@current_intersection_translated_form_values R h2 n j z psi x).
  rewrite /current_intersection_smooth_fibre hPush current_contraction_evaluation -/sig1 -/sig0 eSig.
  exact: (linZ (hom_linear (Ev n k S)) a sig1).
rewrite /current_ambient_cartesian_product hBeta.
exact: (@current_cartesian_product_action R h2 n n k n (U n) (U n) (hU n) (hU n) S Top beta0).
Qed.
End CurrentIntersectionSmoothFibreAction.
