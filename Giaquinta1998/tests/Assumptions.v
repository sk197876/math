(** Assumptions audit of the principal theorems of Giaquinta1998:
    Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1(i) and the Hölder continuity in Lemma 1(ii), p. 232, and the
    blueprint lemmas behind them. *)
From Giaquinta1998 Require Import GmsRadii GmsApproximateLimit
  GmsLebesgueDecay GmsLebesgueNull GmsSphereHolder GmsLemma1.

Print Assumptions gms_hausdorff_null_radii.
Print Assumptions gms_lebesgue_value_approximate_limit.
Print Assumptions gms_decay_lebesgue_value.
Print Assumptions gms_decay_lebesgue_estimate.
Print Assumptions gms_energy_hausdorff_null.
Print Assumptions gms_lebesgue_points_hausdorff_null.
Print Assumptions gms_energy_decay_estimate.
Print Assumptions gms_shell_density.
Print Assumptions gms_campanato_compare.
Print Assumptions gms_4_3_lemma_1.
Print Assumptions gms_4_3_lemma_1_lebesgue.
Print Assumptions gms_4_3_lemma_1_coordinate.
Print Assumptions gms_4_3_lemma_1_coordinate_holder.
