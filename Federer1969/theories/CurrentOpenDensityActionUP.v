(** Federer (1969), 4.1.7, p. 356,
    used on the original open
    half-box in 4.1.31, p. 391:
    specify the literal density integral
    on actual tests of an
    arbitrary original open domain. This
    property selects no current or
    measure representation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces
  MeasureIntegralUP SummableRealFunctionUP CurrentDensityAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_open_current_density_action]: the
    current density pairing of 4.1.7,
    p. 356, on the actual
    original domain U, as in
    the half-box display of 4.1.31,
    p. 391. Neither representation nor
    continuity is assumed separately. *)
Definition is_open_current_density_action
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (mu : set (R_n R n)->\bar R)
    (xi : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) : Prop :=
  forall phi,is_measure_integral mu
    (real_total_integrand (fun x=>pairing (xi x)
      (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m T phi)%:E.

(** Source for [open_current_density_full_action]: the
    preceding property on the whole
    domain is literally the already
    public density action of 4.1.7,
    p. 356. No second current
    construction is introduced. *)
Theorem open_current_density_full_action
    (R : realType) (h2 : (1+1:R)!=0) n m
    (mu : set (R_n R n)->\bar R)
    (xi : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n (fun _=>True)
      (fun x (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) m) :
  @is_open_current_density_action R h2 n m (fun _=>True)
    (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) x) mu xi T <->
    @is_current_density_action R h2 n m mu xi T.
Proof. reflexivity. Qed.
