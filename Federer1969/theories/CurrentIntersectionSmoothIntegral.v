(** Federer (1969), 4.3.20, p. 461. The smooth-density
    computation determines the weighted fibre action for
    an arbitrary first current by regularisation of its
    action on the two fixed compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingDual SmoothTestSpaces CurrentSpaces CurrentVectorSpaces CurrentSmoothLebesgue
  CurrentSmoothDuality EuclideanFundamentalCurrent CurrentAmbientCartesianProduct
  CurrentIntersectionSmoothTests CurrentIntersectionSmoothInputs CurrentIntersectionSmoothFibreMaps
  CurrentIntersectionProductFirstTest CurrentIntersectionSmoothRegularisation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothIntegral.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n l d : nat.
Hypothesis hl : (l<=n)%N.
Local Notation j := (n-l)%N.
Local Notation k := (j+d)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation DT i a := (@current_test_space R h2 i (U i) (hU i) a).
Local Notation TV i a := (@current_test_value R h2 i (U i) (hU i) a).
Local Notation Ev i a := (@current_value R h2 i (U i) (hU i) a).
Local Notation V a := (@current_vector_smooth_space R h2 n (U n) (hU n) a).
Local Notation inc i a := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) a)).
Local Notation L a := (@current_smooth_lebesgue_map R h2 n a).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation H := (@current_intersection_substitution_map R n).
Local Notation s := ((-1:R)^+((n+k) * l)%N).
Local Notation Top := (@euclidean_fundamental_current R h2 n).

Variables (e : (n+d=k+l)%N) (eta : V l).
Variable rho : DT M d.
Local Notation psi := (@current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta).
Variable tau : DT M d.
Hypothesis hTau : forall w, TV M d tau w = A_m_dual (hom_as_linear H) (TV M d rho (H w)).
Variable theta : DT n n.
Local Notation A := (@current_intersection_original_test R h2 n j d rho l e theta).
Local Notation B := (@current_intersection_changed_test R h2 n j d psi tau (inc n n theta)).

(** Source for [current_intersection_smooth_integral]: the
    displayed equation after regularisation in Federer 4.3.20,
    p. 461, retaining the two actual product actions. *)
Theorem current_intersection_smooth_integral (S : C n k) :
  Ev M (k+l)%N (Prod k l S (L l eta)) A =
  s * Ev M (k+n)%N (Prod k n S Top) B.
Proof.
have [a hA] := @current_intersection_product_first_test R h2 n k l (L l eta) A.
have [b hB] := @current_intersection_product_first_test R h2 n k n Top B.
rewrite hA hB.
apply: (@current_intersection_smooth_regularisation R h2 n k a b s _ S)=> xi.
rewrite -hA -hB.
exact: (@current_intersection_smooth_inputs R h2 n l d hl e xi eta rho tau hTau theta).
Qed.
End CurrentIntersectionSmoothIntegral.
