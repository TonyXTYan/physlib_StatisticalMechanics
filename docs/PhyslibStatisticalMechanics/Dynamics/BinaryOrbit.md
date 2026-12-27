# A circular binary in virial balance

Module `PhyslibStatisticalMechanics.Dynamics.BinaryOrbit`, source [`PhyslibStatisticalMechanics/Dynamics/BinaryOrbit.lean`](../../../PhyslibStatisticalMechanics/Dynamics/BinaryOrbit.lean).

In an inertial plane take two particles of mass one with opposite positions
on the unit circle. Their separation is two. In units where G = 4, mutual
gravity supplies exactly the centripetal acceleration at unit angular speed.
This example tests the mechanical assumptions of the long-time virial
theorem independently of any thermodynamic equation of state.

### `PhyslibStatisticalMechanics.BinaryOrbit.exists_circular_binary`

Two particles with Newtonian mutual attraction can have constant positive
kinetic energy, constant negative gravitational energy, bounded scalar
virial and convergent time averages satisfying 2K + U = 0.

```lean
theorem PhyslibStatisticalMechanics.BinaryOrbit.exists_circular_binary :
  ∃ S,
    Fintype.card S.Particle = 2 ∧
      S.externalForces = 0 ∧
        PhyslibStatisticalMechanics.Virial.IsGravitating 4 S ∧
          (∀ (t : ℝ),
              S.kineticEnergy t = 1 ∧
                PhyslibStatisticalMechanics.Virial.gravitationalEnergy 4 S t = -2) ∧
            (∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ |S.virial 0|) ∧
              Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average S.kineticEnergy)
                  Filter.atTop (nhds 1) ∧
                Filter.Tendsto
                  (PhyslibStatisticalMechanics.Virial.average
                    (PhyslibStatisticalMechanics.Virial.gravitationalEnergy 4 S))
                  Filter.atTop (nhds (-2))
```
