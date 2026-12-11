(** Federer (1969), 3.1.18, p. 229,
    used by 4.1.31, p. 391:
    a global diffeomorphism gives an
    actual homeomorphism on its original
    normed ambient spaces. This is
    the whole-domain form of the
    earlier domain/image topology laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormClassZeroTopology NormRegularity
  NormDiffeomorphismUP HomeomorphismUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [norm_global_diffeomorphism_homeomorphism]:
    the actual global coordinate change
    in 4.1.31, p. 391,
    is a homeomorphism by the
    definition of 3.1.18, p. 229.
    Its continuity is derived rather
    than supplied separately. *)
Theorem norm_global_diffeomorphism_homeomorphism
    (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R)
    (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    (F : X -> Y) (g : Y -> X) (k : nat) :
  is_norm_diffeomorphism hNX hNY (fun _=>True) (fun _=>True) F g k ->
  @is_homeomorphism_with_inverse (real_norm_metric_space hNX)
    (real_norm_metric_space hNY) F g.
Proof.
move=> hD; constructor.
- move=> x; exact: (@norm_class_zero_continuous_at R X Y NX NY hNX hNY
    (fun _=>True) F x
    (norm_class_continuous (norm_diffeomorphism_forward_class hD)) Logic.I).
- move=> y; exact: (@norm_class_zero_continuous_at R Y X NY NX hNY hNX
    (fun _=>True) g y
    (norm_class_continuous (norm_diffeomorphism_inverse_class hD)) Logic.I).
- move=> x; exact: (@norm_diffeomorphism_left_inverse R X Y NX NY hNX hNY
    (fun _=>True) (fun _=>True) F g k hD x Logic.I).
- move=> y; exact: (@norm_diffeomorphism_right_inverse R X Y NX NY hNX hNY
    (fun _=>True) (fun _=>True) F g k hD y Logic.I).
Qed.
