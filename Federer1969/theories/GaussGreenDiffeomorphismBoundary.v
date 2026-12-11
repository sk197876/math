(** Federer (1969), 4.1.31, p. 391:
    the actual global C1 image
    sends the original characteristic boundary
    to the same global orientation sign
    times the transformed characteristic boundary.
    Reuse original boundary commutation and
    the actual top-degree image identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  FlatCurrentsUP FlatCurrentBoundary CurrentLocallyFlatBoundary EuclideanCharacteristicCurrent
  EuclideanDistributionMeasureContext EuclideanTopOrientationCurrent
  EuclideanCharacteristicDiffeomorphism TopDegreeDiffeomorphismSignSealed
  SubmanifoldDiffeomorphismCurrentProper CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardBoundary
  NormGlobalDiffeomorphismTopology HomeomorphismUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DiffeomorphismCharacteristicBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variables F g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX Full Full F g 1%N.
Let hImage := @norm_diffeomorphism_maps R X X NX NX hNX hNX
  Full Full F g 1%N hD.
Let hLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX Full F
  ((@norm_class_firstP R X X NX NX hNX hNX Full F).1
    (norm_diffeomorphism_forward_class hD)).
Let hHomeomorphism := @norm_global_diffeomorphism_homeomorphism R X X NX NX
  hNX hNX F g 1%N hD.
Variable A : set X.
Hypothesis hOpen : @open XT A.
Let hOpenImage := @homeomorphism_with_inverse_open_map XT XT F g hHomeomorphism A hOpen.
Let hA := @euclidean_distribution_measure_open R n A hOpen.
Let hAimage := @euclidean_distribution_measure_open R n (F @` A) hOpenImage.
Local Notation E := (@euclidean_characteristic_current R h2 n A hA).
Local Notation Eimage := (@euclidean_characteristic_current R h2 n (F @` A) hAimage).
Local Notation T := (@current_boundary R h2 n m Full hFull E).
Local Notation hPositive := (ltn0Sn m).
Local Notation s := (@TopDegreeDiffeomorphismSign.value R h2 n hPositive F g hD).
Local Notation Proper := (fun A => @submanifold_diffeomorphism_current_proper R h2 n m
  Full Full hFull F g hD A).

(** Source for [gauss_green_diffeomorphism_characteristic_boundary]:
    f# boundary(E_A)=s boundary(E_(f(A)))
    for the original actual locally
    flat image and the SINGLE
    global sign in 4.1.31, p. 391.
    Arbitrary supplied local-flatness evidence
    for the boundary is retained;
    support properness is derived internally. *)
Theorem gauss_green_diffeomorphism_characteristic_boundary
    (hT : @is_locally_flat_current R h2 n m Full hFull T) :
  @CurrentLipschitzPushforward.value R h2 n n m Full Full hFull hFull
    F hImage hLocal T hT (Proper T) =
  s*:@current_boundary R h2 n m Full hFull Eimage.
Proof.
pose hE := @euclidean_open_characteristic_locally_flat R h2 n hPositive A hOpen.
pose hBoundary := @locally_flat_current_boundary R h2 n m Full hFull E hE.
pose hProperE := @submanifold_diffeomorphism_current_proper R h2 n n
  Full Full hFull F g hD E.
have hCommute := @current_lipschitz_pushforward_boundary R h2 n n m
  Full Full hFull hFull F hImage hLocal E hE hProperE (Proper T).
have hTop := @euclidean_characteristic_diffeomorphism R h2 n hPositive F g hD A hOpen.
rewrite hTop linearZ in hCommute.
have hProof := @current_lipschitz_pushforward_proof_independent R h2 n n m
  Full Full hFull hFull F hImage hLocal T hT hBoundary (Proper T) (Proper T).
rewrite hProof; exact: esym hCommute.
Qed.
End DiffeomorphismCharacteristicBoundary.
